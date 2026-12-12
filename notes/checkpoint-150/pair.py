"""Reconstruct the ten remaining two-maximum cases and regenerate their searches."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
OLD = HERE.parent/'checkpoint-149'
sys.path.insert(0, str(OLD))
import pair_check
from solver import (Board, ROWS, compile_engine, controls, covered_rows, parsed,
                    receipts, require, sparse)
from frontier import bits
from rectangles import perm_mask


def build(folder):
    path = folder/'search'
    subprocess.run(['c++', '-std=c++20', '-O3', '-Wall', '-Wextra', str(HERE/'search.cpp'),
                    '-o', str(path)], check=True)
    return path


def word(box):
    a, b = box
    return a | (b << 21)


def write_symmetry(board, folder, item, root, pool, active):
    """Verify a board involution and derive its permutation on all ordinary rectangles."""
    e = item['mark']
    g = item['action']
    u = item['pivot']
    require(type(u) is int and 0 <= u < 336 and active[u], 'Pivot must be residual')
    require(len(g) == 42 and all(type(x) is int for x in g) and
            sorted(g) == list(range(42)) and all(g[g[x]] == x for x in g), 'Not an involution')
    move = perm_mask(bytes(g))
    for r in range(21):
        for c in range(21):
            a, b = sorted((g[r], g[c+21]))
            require(a < 21 <= b and (ROWS[r] >> c & 1) == (ROWS[a] >> (b-21) & 1),
                    'Board changed')
    fixed = {word(board.maximum[j]) for j in root['maximum']}
    require({move(x) for x in fixed} == fixed and
            move(word(board.other[e])) == word(board.other[e]), 'Pair or mark moved')
    r, c = board.cells[u]
    require(sorted((g[r], g[c+21])) == [r, c+21], 'Pivot moved')
    perm = np.array([board.index[move(word(box))] for box in board.other])
    require(np.array_equal(perm[perm], np.arange(len(perm))) and np.array_equal(pool[perm], pool),
            'Initial pool not preserved')
    dest = folder/f'{e}.sym'
    dest.write_text(' '.join(map(str, [u, *perm]))+'\n')
    return dest


def prepare(board, folder):
    journal = receipts(OLD/'trees-40.tsv') | receipts(OLD/'trees-60.tsv')
    direct, roots, labels, weights, inherited = pair_check.prepare(board, journal)
    old = pair_check.summarize(direct, inherited, journal)
    require(old == json.loads((OLD/'pair-progress.json').read_bytes()) and old['remaining'] == 10,
            'Earlier inventory differs')
    pending = inherited - journal.keys()
    require(len(pending) == 10, 'Unexpected initial cases')
    jobs = {}
    mat = sparse(board)
    # The order is a proof order. A result with omissions is conditional on
    # earlier results until all ten have been reproduced.
    for item in json.loads((HERE/'pair-inputs.json').read_bytes()):
        i, e = key = item['pair_class'], item['mark']
        require(key in pending, 'Duplicate or unexpected mark')
        root = direct['roots'][i]
        masks, w = roots[i]
        mass, load = labels[key]
        active = np.array([bool(masks[r] >> c & 1) for r, c in board.cells])
        active[mat.indices[mat.indptr[e]:mat.indptr[e+1]]] = False
        original = np.array(w, dtype=np.int64)
        loads = mat @ original
        pool = (loads <= load) & (mat @ (active*original) >= int(original.sum()) - 11*load)
        pool[e] = False
        drop = set()
        for f in item['omit']:
            require((i, f) not in pending, 'Unproved or cyclic tie dependency')
            prior, = [v for v in root['marks'] if v['mark'] == f]
            require(prior['load'] == load, 'Omission is not tied for heaviest')
            axes = list(bits(word(board.other[f])))
            sym = board.stabilizer(root['maximum'], root['physical_pairs'])
            orbit = {board.index[sum(1 << g[t] for t in axes)] for g in sym}
            require(len(orbit) == prior['multiplicity'] and min(orbit) == f and
                    e not in orbit and drop.isdisjoint(orbit) and
                    all(loads[j] == load for j in orbit), 'Invalid omitted orbit')
            drop.update(orbit)
        pool[sorted(drop)] = False
        alt = item.get('weights', weights[key])
        require(len(alt) == 336 and all(type(x) is int and 0 <= x <= 10**6 for x in alt)
                and not any(np.array(alt)[~active]), 'Invalid secondary weighting')
        options = []
        if drop or 'action' in item:
            path = folder/f'{i}-{e}.omit'
            path.write_text(' '.join(map(str, sorted(drop)))+'\n')
            options.append(path)
        if 'action' in item:
            options.append(write_symmetry(board, folder, item, root, pool, active))
        require(key != (0, 4787) or not options, 'Original solver needs full pool')
        jobs[key] = (12, masks, w, alt, options, mass, load, int(pool.sum()))
        pending.remove(key)
    require(not pending, 'Uncovered mark')
    return jobs


def solve(board, binary, key, job):
    i, e = key
    slots, masks, w, alt, options, mass, load, size = job
    data = ' '.join(map(str, [slots, *masks, *w, *alt, e]))+'\n'
    result = subprocess.check_output([binary, board.path, *options], input=data, text=True)
    row = result.split()
    if row[0] == 'COVER':
        axes = list(map(int, row[8:]))
        boxes = [board.other[e], *zip(axes[::2], axes[1::2], strict=True)]
        require(len(boxes) <= slots and all(not (a & ~b) for a, b in zip(masks, covered_rows(boxes))),
                'Invalid cover witness')
        return result.strip()
    line = ' '.join([row[0], str(i), row[1], str(mass), *row[2:]])
    require(parsed(line)[:5] == (i, e, mass, load, size), 'Pool or mark changed')
    return line


def run(args):
    with TemporaryDirectory() as name:
        folder = Path(name)
        board = Board(folder)
        jobs = prepare(board, folder)
        if not args.generate:
            saved = receipts(HERE/'pairs.tsv')
            require(saved.keys() == jobs.keys(), 'Wrong journal inventory')
            for (i, e), job in jobs.items():
                require(parsed(saved[i, e])[:5] == (i, e, *job[-3:]), 'Journal input differs')
        if args.audit_only:
            print('All ten inputs, dependencies and symmetries verified. No searches replayed.')
            return
        previous = compile_engine(folder, False)
        current = build(folder)
        for binary in (previous, current):
            controls(binary, board)

        def replay(key):
            line = solve(board, previous if key == (0, 4787) else current, key, jobs[key])
            require(line.startswith('EXCLUDED '), line)
            if not args.generate:
                require(saved[key] == line, f'Counters differ for {key}: {line}')
            print(line, flush=True)
            return key, line

        # Start the larger tasks first. A conclusion is issued only after
        # all results have been obtained, including those they depend on.
        order = sorted(jobs, key=lambda k: k not in [(0, 7323), (0, 4787), (2, 11272)])
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            results = dict(workers.map(replay, order))
        require(results.keys() == jobs.keys(), 'Missing decisions')
        if args.generate:
            with args.generate.open('x') as out:
                for key in jobs:
                    print(results[key], file=out)
        print(f'All ten exclusions reproduced in {sum(parsed(x)[5] for x in results.values())} nodes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--generate', type=Path, help='Regenerate into a new file without reading pairs.tsv')
    mode.add_argument('--audit-only', action='store_true')
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    require(args.jobs > 0, 'Positive worker count required')
    run(args)
