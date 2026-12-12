"""Rebuild the four remaining first marks and check the last threshold cuts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

import numpy as np

from companions import HERE, Board, certificates, grouped_binary, require, setup, sparse
from refine import check_record


def inventory(board):
    _, inputs, summary = setup(board)
    require(summary == json.loads((HERE/'companions.json').read_bytes()), 'Wrong intermediate inventory')
    first, *others = summary['cases']
    require(first['mark'] == 127, 'Expected first mark 127')
    history = (HERE/'mark-127.tsv').read_text().splitlines()
    for j, line in zip(first['representatives'], history, strict=True):
        check_record(line, j, first['initial_pool'])
    mat = sparse(board)
    weights = certificates(HERE/'one-weights.json.gz')
    result, tasks = [], []
    for row in others:
        e = row['mark']
        v = np.array(weights[0, e], dtype=np.int64)
        loads = mat @ v
        pending = []
        for j in row['representatives']:
            if 56*loads[j] >= 5*v.sum():
                pending.append(j)
            else:
                tasks.append((e, j, row['initial_pool']))
        require(row['representatives'][:len(pending)] == pending, 'Remaining list must be a prefix')
        r, c = board.other[e]
        a, b = board.maximum[0]
        require(sorted([r.bit_count(), c.bit_count()]) == [4, 7], 'Unexpected remaining shape')
        result.append(dict(first=e, common_cells=(r & a).bit_count()*(c & b).bit_count(),
                           remaining=len(pending), second=pending))
    require([row['first'] for row in result] == [144, 151, 1265, 2392], 'Unexpected first marks')
    count = sum(row['remaining'] for row in result)
    require(len(tasks) + len(history) + count == summary['remaining_orbits'], 'Incomplete split')
    return inputs, tasks, dict(first_marks=21, excluded_first=17, open_first=4,
                              excluded_on_127=len(history), threshold_exclusions=len(tasks),
                              open_second=count, cases=result)


def run(args):
    with TemporaryDirectory() as name:
        folder = Path(name)
        board = Board(folder)
        inputs, tasks, summary = inventory(board)
        if args.inventory:
            with args.inventory.open('x') as out:
                print(json.dumps(summary, indent=2), file=out)
            return
        require(summary == json.loads((HERE/'remaining.json').read_bytes()), 'Frontier differs')
        if not args.generate:
            rows = (HERE/'threshold.tsv').read_text().splitlines()
            for (e, j, size), row in zip(tasks, rows, strict=True):
                label, record = row.split(' ', 1)
                require(int(label) == e, 'Wrong first mark')
                check_record(record, j, size)
        if args.audit_only:
            print('Final one-maximum inventory and branch labels checked. No searches repeated.')
            return
        binary = grouped_binary(folder)

        def check(task):
            e, j, size = task
            line = subprocess.check_output([binary, board.path, str(j)], input=inputs[e], text=True).strip()
            require(line.startswith('BRANCH_EXCLUDED '), line)
            check_record(line, j, size)
            return f'{e} {line}'

        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            results = list(workers.map(check, tasks))
        if args.generate:
            with args.generate.open('x') as out:
                for row in results:
                    print(row, file=out)
        else:
            require(results == rows, 'Different threshold journal')
        print(f'{len(results)} threshold exclusions in {sum(int(r.split()[4]) for r in results)} nodes')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--inventory', type=Path)
    mode.add_argument('--generate', type=Path)
    mode.add_argument('--audit-only', action='store_true')
    p.add_argument('--jobs', type=int, default=1)
    args = p.parse_args()
    require(args.jobs > 0, 'Positive worker count required')
    run(args)
