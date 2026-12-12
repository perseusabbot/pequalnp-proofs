"""Rebuild the two-maximum inventory and replay the new exclusions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from solver import (Board, HERE, PRIOR, ROWS, certificates, compile_engine, controls,
                    covered_rows, parsed, query, receipts, require)
from pair_trees import inventory
import fixed_mark


def prepare(board, journal):
    prior = json.loads((PRIOR/'pair-progress.json').read_bytes())
    previous = receipts(PRIOR/'pair-trees.tsv')
    require(previous.keys().isdisjoint(journal), 'Duplicated historical mark')
    weights = certificates(PRIOR/'pair-tree-weights.json.gz')
    # Recheck all 169 direct decisions and every new and inherited pool.
    direct, roots, labels = inventory(board, weights, previous | journal)
    frac, weights[fixed_mark.KEY] = fixed_mark.check(board, roots)
    require(frac == json.loads((HERE/'fixed-mark.json').read_bytes()), 'Fractional optimum differs')
    inherited = labels.keys() - previous.keys()
    require(len(previous) == 108 and len(inherited) == prior['remaining'] == 123,
            'Inherited cases differ')
    for i, row in enumerate(prior['roots']):
        require(row['maximum'] == direct['roots'][i]['maximum'] and
                row['open_marks'] == sorted(e for j, e in inherited if j == i),
                'Wrong inherited mark list')
    return direct, roots, labels, weights, inherited


def summarize(direct, inherited, journal):
    pending = inherited - journal.keys()
    classes = []
    for i, root in enumerate(direct['roots']):
        opened = sorted(e for j, e in pending if j == i)
        new = [parsed(v)[5] for (j, _), v in journal.items() if j == i]
        classes.append(dict(pair_class=i, maximum=root['maximum'], common_cells=root['common_cells'],
                            physical_pairs=root['physical_pairs'], total=root['marked_orbits'],
                            previous_open=sum(j == i for j, _ in inherited), new_exclusions=len(new),
                            new_nodes=sum(new), remaining=len(opened), open_marks=opened))
    total = sum(row['total'] for row in classes)
    require(total == 400 and sum(row['new_exclusions'] for row in classes) == len(journal),
            'Inconsistent pair count')
    return dict(total=total, previous_exclusions=total-len(inherited), new_exclusions=len(journal),
                excluded=total-len(pending), remaining=len(pending),
                complete_physical_pairs=sum(r['physical_pairs'] for r in classes if not r['remaining']),
                new_nodes=sum(r['new_nodes'] for r in classes), roots=classes)


def run(args):
    first = receipts(HERE/'trees-40.tsv')
    second = receipts(HERE/'trees-60.tsv')
    require(first.keys().isdisjoint(second) and first and second, 'Missing or overlapping searches')
    journal = first | second
    with TemporaryDirectory() as name:
        folder = Path(name)
        board = Board(folder)
        direct, roots, labels, weights, inherited = prepare(board, journal)
        report = summarize(direct, inherited, journal)
        if args.output:
            args.output.write_text(json.dumps(report, indent=2)+'\n')
        else:
            require(report == json.loads((HERE/'pair-progress.json').read_bytes()), 'Summary differs')
        if args.audit_only:
            print('Inventory and direct checks passed. No trees repeated.')
        else:
            keys = sorted(journal, key=lambda k: (-parsed(journal[k])[5], k))
            if args.sample:
                keys = keys[-args.sample:]
            if args.case:
                k = tuple(args.case)
                require(k in inherited, 'Use one of the 123 marked cases inherited from Checkpoint 148')
                keys = [k]
            binaries = {fast: compile_engine(folder, fast) for fast in {k in first for k in keys}}
            for binary in binaries.values():
                controls(binary, board)

            def check(key):
                i, e = key
                row, = query(binaries[key in first], board, 12, *roots[i], [(e, weights[key])])
                require((int(row[1]), int(row[2])) == (e, labels[key][1]), 'Incorrect mark or load')
                if row[0] == 'COVER':
                    axes = list(map(int, row[8:]))
                    boxes = [board.maximum[j] for j in direct['roots'][i]['maximum']]
                    boxes += [board.other[e], *zip(axes[::2], axes[1::2], strict=True)]
                    require(len(boxes) <= 14 and covered_rows(boxes) == list(ROWS), 'Invalid witness')
                    return json.dumps(dict(cover=boxes, pair_class=i, mark=e))
                line = ' '.join([row[0], str(i), row[1], str(labels[key][0]), *row[2:]])
                require(parsed(line)[:4] == (*key, *labels[key]), 'Malformed solver output')
                return line

            if args.case:
                print(check(keys[0]))
                return
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                for key, line in zip(keys, pool.map(check, keys), strict=True):
                    require(line == journal[key], f'Search differs at {key}: {line}')
            print(f'{len(keys)}/{len(journal)} searches reproduced with identical counters')
    print(f"{report['excluded']}/{report['total']} marked cases excluded; "
          f"{report['new_nodes']} new nodes; {report['remaining']} open")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--sample', type=int, help='Repeat the N shortest searches')
    mode.add_argument('--case', nargs=2, type=int, metavar=('CLASS', 'MARK'))
    mode.add_argument('--audit-only', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    require(args.jobs > 0 and (args.sample is None or args.sample > 0), 'Invalid job or sample count')
    run(args)
