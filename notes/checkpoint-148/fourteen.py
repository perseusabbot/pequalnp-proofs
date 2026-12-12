"""Check the entire exactly-three-maximum reduction for a fourteen-cover."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
NOTES = HERE.parent
sys.path.insert(0, str(NOTES / 'checkpoint-142'))
from frontier import Board, covered_rows, parsed, receipts, require
from frontier_dual import certificates, check as check_certificate
from frontier_filter import rows, sparse, obstruction


def compile_search(tmp, reference):
    binary = tmp / 'marked'
    args = ['-DREFERENCE', '-Wno-return-type'] if reference else []
    subprocess.run(['c++', '-std=c++20', '-O3', *args, str(HERE / 'marked.cpp'),
                    '-o', str(binary)], check=True)
    return binary


def query(binary, board, slots, masks, w, jobs):
    data = [' '.join(map(str, [slots, *masks, *w]))]
    data.extend(' '.join(map(str, [*alt, e])) for e, alt in jobs)
    lines = subprocess.check_output([binary, board.path], text=True,
                                    input='\n'.join(data)+'\n').splitlines()
    require(len(lines) == len(jobs), 'Missing or extra decisions')
    return [line.split() for line in lines]


def controls(binary, board):
    cells = [(0, 1), (1, 2), (2, 12)]
    pick = next(j for j, (a, b) in enumerate(board.other)
                if a & 1 and b & 2 and all(not (a >> r & 1 and b >> c & 1) for r, c in cells[1:]))
    for length, slots, yes in [(1, 1, True), (3, 2, False), (3, 3, True)]:
        masks = [0]*21
        for r, c in cells[:length]:
            masks[r] |= 1 << c
        w = [int(cell in cells[:1 if length > slots else length]) for cell in board.cells]
        alt = [int(cell in cells[1:length]) for cell in board.cells]
        # Repeat with all weights zero to exercise the area-only path.
        for row in query(binary, board, slots, masks, w, [(pick, alt), (pick, [0]*336)]):
            require(row[0] == ('COVER' if yes else 'EXCLUDED') and int(row[1]) == pick,
                    'Control decision differs')
            if yes:
                axes = list(map(int, row[8:]))
                boxes = [board.other[pick], *zip(axes[::2], axes[1::2], strict=True)]
                hit = covered_rows(boxes)
                require(len(boxes) <= slots and all(not (a & ~b) for a, b in zip(masks, hit)),
                        'Invalid positive control')
    return 6


def inventory(board, weights, journal):
    """Independently establish the partition, including all earlier direct certificates."""
    direct = rows(NOTES / 'checkpoint-142/completed14/three-filter.tsv')
    dual = certificates(NOTES / 'checkpoint-143/three-dual.json.gz')
    old = set(direct) | set(dual)
    require(len(old) == len(direct) + len(dual) and not old.intersection(weights),
            'Overlapping methods')
    # Historical search receipts are used only to label the progress since checkpoint 147.
    for name in ['checkpoint-143/three.tsv', 'checkpoint-144/new-trees.tsv',
                 'checkpoint-145/new-trees.tsv', 'checkpoint-147/new-trees.tsv']:
        old.update(receipts(NOTES / name))
    require(len(old) == 5637 and old <= (direct.keys() | dual.keys() | weights.keys()),
            'Historical marked inventory differs')
    prior = json.loads((NOTES / 'checkpoint-147/fourteen.json').read_bytes())
    mat = sparse(board)
    roots, marks, orbits = {}, {}, []
    for i, seed in enumerate(board.seeds):
        masks, w, labels = board.root(i)
        roots[i] = (masks, w)
        marks.update({(i, e): value for e, value in labels.items()})
        holes = np.array([bool(masks[r] >> c & 1) for r, c in board.cells])
        orig = np.array(w, dtype=np.int64)
        loads = mat @ orig
        keys = {(i, e) for e in labels}
        history = prior['orbits'][i]
        require([*history['maximum'], history['physical_triples']] == seed and
                history['total_marks'] == len(keys) and history['remaining'] == len(keys-old),
                f'Previous inventory mismatch at orbit {i}')
        for key in keys:
            _, e = key
            mass, load = labels[e]
            if key in direct:
                m, kind, value = direct[key]
                require(mass == m and obstruction(mat, holes, orig, loads, e) == (kind, value),
                        f'Filter check failed at {key}')
            elif key in dual:
                check_certificate(mat, holes, orig, loads, e, dual[key])
            else:
                require(key in weights, f'No search input for {key}')
                active = holes.copy()
                active[mat.indices[mat.indptr[e]:mat.indptr[e+1]]] = False
                require(not np.any(np.array(weights[key])[~active]), f'Covered cell weighted at {key}')
                if journal is not None:
                    # Independent reconstruction of the original heaviest-companion pool.
                    allowed = (loads <= load) & (mat @ (active*orig) >= int(orig.sum()) - 10*load)
                    allowed[e] = False
                    require(parsed(journal[key])[:5] == (i, e, mass, load, int(allowed.sum())),
                            f'Marked pool differs at {key}')
        orbits.append(dict(orbit=i, maximum=seed[:-1], physical_triples=seed[-1],
                           marks=len(keys), physical_marks=sum(m for m, _ in labels.values()),
                           filters=len(keys & direct.keys()), certificates=len(keys & dual.keys()),
                           trees=len(keys & weights.keys()), new_exclusions=len(keys-old)))
    require(len(marks) == 6863 and marks.keys() == (direct.keys() | dual.keys() | weights.keys()),
            'Incomplete or extraneous case inventory')
    return roots, marks, old, orbits


def search(board, binary, roots, marks, weights, keys, jobs):
    # Batch up to eight queries sharing a root to amortize geometry construction.
    def run(batch):
        i = batch[0][0]
        results = query(binary, board, 11, *roots[i], [(key[1], weights[key]) for key in batch])
        lines = {}
        for key, row in zip(batch, results, strict=True):
            line = ' '.join([row[0], str(i), row[1], str(marks[key][0]), *row[2:]])
            require(row[0] == 'EXCLUDED', f'Positive result at {key}: {line}')
            require(parsed(line)[:4] == (*key, *marks[key]), f'Decision differs at {key}')
            lines[key] = line
        return lines

    batches = []
    for i in roots:
        same = [key for key in keys if key[0] == i]
        # Mix costly and cheap queries within each batch.
        width = (len(same)+7)//8
        batches.extend(same[j::width] for j in range(width))
    order = {key: j for j, key in enumerate(keys)}
    batches.sort(key=lambda b: order[b[0]])
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return {key: line for block in pool.map(run, batches) for key, line in block.items()}


def summary(journal, old, orbits, controls_passed):
    counts = {k: parsed(v)[5] for k, v in journal.items()}
    for item in orbits:
        item['nodes'] = sum(v for (i, _), v in counts.items() if i == item['orbit'])
    return dict(orbits=orbits, physical_triples=sum(x['physical_triples'] for x in orbits),
                total_marks=sum(x['marks'] for x in orbits), previous_exclusions=len(old),
                new_exclusions=len(journal.keys()-old), new_nodes=sum(counts[k] for k in counts.keys()-old),
                filters=sum(x['filters'] for x in orbits), certificates=sum(x['certificates'] for x in orbits),
                trees=len(journal), total_nodes=sum(counts.values()), replayed_controls=controls_passed,
                sha256={f: sha256((HERE / f).read_bytes()).hexdigest()
                        for f in ['marked.cpp', 'trees.tsv', 'tree-weights.json.gz']})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--reference', action='store_true', help='Use the original Checkpoint 141 engine')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--sample', type=int, help='Test this many trees spread over the participating orbits')
    mode.add_argument('--audit-only', action='store_true', help='Check direct evidence and inputs, skip tree replay')
    mode.add_argument('--generate', type=Path, help='Recompute all trees from weights into a new journal')
    parser.add_argument('--output', type=Path, help='Write a new summary after checking a supplied journal')
    args = parser.parse_args()
    require(args.jobs > 0 and (args.sample is None or args.sample > 0), 'Invalid job or sample size')
    weights = certificates(HERE / 'tree-weights.json.gz')
    journal = None if args.generate else receipts(HERE / 'trees.tsv')
    require(journal is None or weights.keys() == journal.keys(), 'Incomplete search journal')
    with TemporaryDirectory() as name:
        folder = Path(name)
        board = Board(folder)
        binary = compile_search(folder, args.reference)
        count = controls(binary, board)
        roots, marks, old, orbits = inventory(board, weights, journal)
        print('Rechecked all direct certificates, orbit inventories and six controls', flush=True)
        if args.generate:
            keys = sorted(weights, key=lambda k: sum(weights[k]))
        else:
            keys = sorted(weights, key=lambda k: (-parsed(journal[k])[5], k))
            if args.sample:
                buckets = [[k for k in reversed(keys) if k[0] == i] for i in roots]
                keys = [b[j] for j in range(max(map(len, buckets))) for b in buckets if j < len(b)][:args.sample]
            elif args.audit_only:
                keys = []
        found = search(board, binary, roots, marks, weights, keys, args.jobs)
        require(found.keys() == set(keys), 'Missing replay decisions')
        if args.generate:
            with args.generate.open('x') as out:
                out.writelines(found[k]+'\n' for k in sorted(found))
            print(len(found), 'trees regenerated')
            return
        for key, line in found.items():
            require(line == journal[key], f'Counters differ at {key}: {line}')
        report = summary(journal, old, orbits, count)
        if args.output:
            args.output.write_text(json.dumps(report, indent=2)+'\n')
        else:
            require(report == json.loads((HERE / 'fourteen.json').read_bytes()), 'Summary differs')
        print(f"{len(found)}/{len(weights)} trees repeated, {report['total_nodes']} recorded nodes, "
              f"{report['total_marks']} marks across {report['physical_triples']} triples")


if __name__ == '__main__':
    main()
