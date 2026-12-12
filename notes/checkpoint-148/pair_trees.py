"""Verify the two-maximum search or try one of its remaining marked cases."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from fourteen import (HERE, Board, certificates, compile_search, controls, covered_rows,
                      parsed, query, receipts, require, sparse)
from frontier import ROWS
import two_maximum


def inventory(board, weights, journal):
    two_maximum.configure(HERE.parent)
    initial = []
    direct = two_maximum.verify(board, initial)
    require(direct == json.loads((HERE/'two-maximum.json').read_bytes()), 'Direct checks differ')
    mat = sparse(board)
    roots, marks = {}, {}
    for i, row in enumerate(direct['roots']):
        covered = covered_rows([board.maximum[j] for j in row['maximum']])
        masks = [a & ~b for a, b in zip(ROWS, covered)]
        roots[i] = masks, initial[i]
        present = np.array([bool(masks[r] >> c & 1) for r, c in board.cells])
        w = np.array(initial[i], dtype=np.int64)
        loads = mat @ w
        for mark in row['marks']:
            if not mark.get('open'):
                continue
            e, mass, load = mark['mark'], mark['multiplicity'], mark['load']
            key = i, e
            marks[key] = mass, load
            active = present.copy()
            active[mat.indices[mat.indptr[e]:mat.indptr[e+1]]] = False
            require(key in weights and not np.any(np.array(weights[key])[~active]),
                    f'Invalid second weights for {key}')
            if key in journal:
                # The tree starts with the original heaviest-mark pool, before iterative filters.
                pool = (loads <= load) & (mat @ (w*active) >= int(w.sum()) - 11*load)
                pool[e] = False
                require(parsed(journal[key])[:5] == (i, e, mass, load, int(pool.sum())),
                        f'Incorrect tree input for {key}')
    require(journal.keys() <= marks.keys() == weights.keys(), 'Different marked inventories')
    return direct, roots, marks


def replay(args):
    weights = certificates(HERE/'pair-tree-weights.json.gz')
    journal = receipts(HERE/'pair-trees.tsv')
    require(journal and args.jobs > 0, 'Missing journal or invalid thread count')
    with TemporaryDirectory() as name:
        folder = Path(name)
        board = Board(folder)
        direct, roots, marks = inventory(board, weights, journal)
        binary = compile_search(folder, args.reference)
        controls(binary, board)

        def run(key):
            i, e = key
            row, = query(binary, board, 12, *roots[i], [(e, weights[key])])
            require(int(row[1]) == e and int(row[2]) == marks[key][1], 'Wrong mark or load')
            line = ' '.join([row[0], str(i), row[1], str(marks[key][0]), *row[2:]])
            if row[0] == 'COVER':
                axes = list(map(int, row[8:]))
                boxes = [board.maximum[j] for j in direct['roots'][i]['maximum']]
                boxes += [board.other[e], *zip(axes[::2], axes[1::2], strict=True)]
                require(len(boxes) <= 14 and covered_rows(boxes) == list(ROWS), 'Invalid cover')
                return json.dumps(dict(cover=boxes, pair_class=i, mark=e))
            require(parsed(line)[:4] == (*key, *marks[key]), 'Unexpected solver output')
            return line

        if args.case:
            key = tuple(args.case)
            require(key in marks, 'Choose a marked case requiring a tree')
            print(run(key))
            return
        keys = sorted(journal, key=lambda k: (-parsed(journal[k])[5], k))
        if args.sample:
            require(args.sample > 0, 'Invalid sample size')
            keys = keys[-args.sample:]
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            for key, line in zip(keys, workers.map(run, keys), strict=True):
                require(line == journal[key], f'Replay differs at {key}: {line}')

    roots = []
    for i, row in enumerate(direct['roots']):
        pending = sorted(e for j, e in marks.keys()-journal.keys() if j == i)
        roots.append(dict(pair_class=i, maximum=row['maximum'], total=row['marked_orbits'],
                          direct=row['marked_orbits']-row['remaining'],
                          tree_exclusions=row['remaining']-len(pending), remaining=len(pending),
                          open_marks=pending))
    total = direct['marked_orbits']
    report = dict(total=total, direct=total-len(marks), trees=len(journal),
                  nodes=sum(parsed(v)[5] for v in journal.values()), remaining=len(marks)-len(journal),
                  roots=roots)
    if args.output:
        args.output.write_text(json.dumps(report, indent=2)+'\n')
    else:
        require(report == json.loads((HERE/'pair-progress.json').read_bytes()), 'Summary differs')
    print(f"{len(keys)}/{len(journal)} trees repeated, {report['nodes']} recorded nodes, "
          f"{total-report['remaining']}/{total} marked pair cases excluded")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--reference', action='store_true')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--sample', type=int, help='Repeat the shortest N trees')
    mode.add_argument('--case', nargs=2, type=int, metavar=('CLASS', 'MARK'))
    parser.add_argument('--output', type=Path)
    replay(parser.parse_args())
