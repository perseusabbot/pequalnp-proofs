"""Verify a complete second split for mark 127, or try a slice of a remaining mark."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from companions import HERE, Board, grouped_binary, require, setup
from single import ROWS, covered_rows


def check_record(line, j, size):
    kind, *xs = line.split()
    require(kind == 'BRANCH_EXCLUDED' and len(xs) == 6, 'Malformed branch record')
    actual, pool, nodes, terminal, empty, branches = map(int, xs)
    require(actual == j and pool == size and nodes > 0 and min(terminal, empty, branches) >= 0
            and terminal+empty+branches <= nodes, 'Invalid branch counts')
    return nodes


def run(args):
    with TemporaryDirectory() as name:
        folder = Path(name)
        board = Board(folder)
        _, inputs, summary = setup(board)
        require(summary == json.loads((HERE/'companions.json').read_bytes()), 'Frontier differs')
        require(args.mark == 127 or args.generate, 'Use --generate to explore a new first mark')
        case, = [v for v in summary['cases'] if v['mark'] == args.mark]
        e, size = case['mark'], case['initial_pool']
        reps = case['representatives']
        last = len(reps) if args.stop is None else args.stop
        require(0 <= args.start < last <= len(reps), 'Invalid slice')
        keys = reps[args.start:last]
        saved = {}
        if not args.generate:
            rows = (HERE/'mark-127.tsv').read_text().splitlines()
            for j, line in zip(reps, rows, strict=True):
                check_record(line, j, size)
                saved[j] = line
        if args.audit_only:
            print(f'Checked {len(saved)} input labels and records. No branches repeated.')
            return
        binary = grouped_binary(folder)

        def check(j):
            line = subprocess.check_output([binary, board.path, str(j)],
                                           input=inputs[e], text=True).strip()
            if line.startswith('COVER '):
                _, index, *axes = line.split()
                axes = list(map(int, axes))
                family = [board.maximum[0], board.other[e], board.other[j],
                          *zip(axes[::2], axes[1::2], strict=True)]
                require(int(index) == j and len(family) <= 14 and covered_rows(family) == list(ROWS),
                        'Invalid witness')
                raise RuntimeError(f'Full cover found {family}')
            count = check_record(line, j, size)
            if saved:
                require(line == saved[j], f'Replay differs for second mark {j}')
            return line, count

        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            results = list(workers.map(check, keys))
        if args.generate:
            with args.generate.open('x') as out:
                for line, _ in results:
                    print(line, file=out)
        print(f'{len(results)}/{len(reps)} branches excluded on mark {e}, '
              f'{sum(n for _, n in results)} nodes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mark', type=int, default=127)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    parser.add_argument('--jobs', type=int, default=1)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--generate', type=Path)
    mode.add_argument('--audit-only', action='store_true')
    args = parser.parse_args()
    require(args.jobs > 0, 'Positive worker count required')
    run(args)
