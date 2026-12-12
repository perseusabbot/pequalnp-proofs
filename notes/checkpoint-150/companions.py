"""Check the one-maximum searches and reconstruct the second marked choices."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

from pair import HERE, build, solve, word
from single import Board, bits, certificates, covered_rows, prepare, require, sparse


# Different search schedules use the same initial pool and secondary weights.
ORDINARY = [6, 14, 29, 128, 140, 143, 431, 1470]
GROUPED = [116, 124, 1264]
PENDING = [127, 144, 151, 1265, 2392]


def group_input(residual, weights, representatives):
    return ' '.join(map(str, [*np.where(residual, weights, -1), *representatives]))+'\n'


def action(board, stabilizer, e, pool, weights):
    """Reconstruct the stabilizer of the first mark, then label each orbit by its minimum ID."""
    axes = list(bits(word(board.other[e])))
    group = [g for g in stabilizer if sum(1 << g[u] for u in axes) == word(board.other[e])]
    labels = np.full(len(pool), -1, dtype=np.int64)
    for j in np.flatnonzero(pool):
        if labels[j] >= 0:
            continue
        axes = list(bits(word(board.other[j])))
        orbit = {board.index[sum(1 << g[u] for u in axes)] for g in group}
        require(min(orbit) == j and all(pool[k] and labels[k] == -1 for k in orbit),
                'Invalid companion orbit')
        labels[list(orbit)] = j
    require(np.array_equal(labels >= 0, pool), 'Orbit labels are incomplete')
    for g in group:
        for u, (r, c) in enumerate(board.cells):
            a, b = sorted((g[r], g[21+c]))
            require(weights[board.cell_ids[a, b-21]] == weights[u], 'Pricing breaks symmetry')
    return len(group), labels


def setup(board):
    masks, w, marks = prepare(board)
    inventory = json.loads((HERE/'single.json').read_bytes())
    require(sorted(ORDINARY+GROUPED+PENDING) == inventory['passed_to_search'], 'Incomplete split')
    sizes = {m['mark']: m['initial_pool'] for m in inventory['marks']}
    certs = certificates(HERE/'one-weights.json.gz')
    restricted = json.loads((HERE/'restricted.json').read_bytes())
    require(sorted(map(int, restricted)) == PENDING, 'Missing restricted weights')
    mat = sparse(board)
    rank = np.array(w, dtype=np.int64)
    root = mat @ rank
    stabilizer = board.stabilizer([0], 168)
    work, previous, branches = {}, {}, []
    for e in ORDINARY + GROUPED + PENDING:
        alt = certs[0, e]
        mass, load = marks[e]
        if e in ORDINARY:
            work[e] = (13, masks, w, alt, [], mass, load, sizes[e])
            continue
        residual = rank > 0
        residual[mat.indices[mat.indptr[e]:mat.indptr[e+1]]] = False
        pool = (root <= load) & (mat @ (rank*residual) + 12*load >= rank.sum())
        pool[e] = False
        require(int(pool.sum()) == sizes[e], 'Initial pool changed')
        order, labels = action(board, stabilizer, e, pool, alt)
        v = np.array(alt, dtype=np.int64)
        values = mat @ v
        if e in PENDING:
            # If all twelve choices fall below the proposed threshold,
            # only the restricted pool remains. Its emptiness is tested by search.
            eligible = pool & (45*values >= 4*v.sum())
            reps = np.arange(len(labels)) == labels
            ids = sorted(map(int, np.flatnonzero(reps & eligible)), key=lambda k: (-values[k], k))
            require(ids and np.all(values[pool] == values[labels[pool]]), 'Invalid second marks')
            previous[e] = group_input(residual, v, labels)
            branches.append(dict(mark=e, stabilizer_order=order,
                                 initial_pool=int(pool.sum()), secondary_demand=int(v.sum()),
                                 average_orbits=int((reps & (12*values >= v.sum())).sum()),
                                 eligible_members=int(eligible.sum()), remaining_orbits=len(ids),
                                 representatives=ids))
            labels[eligible] = -1
            raw = restricted[str(e)]
            require(len(raw) == 336 and all(type(z) is int and 0 <= z <= 10**6 for z in raw),
                    'Bad restricted weights')
            v = np.array(raw, dtype=np.int64)
            require(v.sum() > 0 and not v[~residual].any(), 'Weight outside the uncovered set')
        # For the internal group split only loads must be constant on each
        # orbit. The C++ engine checks this independently as well.
        active = labels >= 0
        costs = mat @ v
        require(np.array_equal(costs[active], costs[labels[active]]), 'Unequal load within orbit')
        trial = (np.arange(len(labels)) == labels) & (12*costs >= v.sum())
        work[e] = (group_input(residual, v, labels), int(trial.sum()), int(active.sum()))
    return work, previous, dict(direct=inventory['direct_exclusions'], search=sorted(ORDINARY+GROUPED),
                                open_marks=PENDING, average_orbits=sum(b['average_orbits'] for b in branches),
                                remaining_orbits=sum(b['remaining_orbits'] for b in branches), cases=branches)


def grouped_binary(folder):
    path = folder/'orbits'
    subprocess.run(['c++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-Wno-return-type',
                    str(HERE/'orbits.cpp'), '-o', str(path)], check=True)
    return path


def run(args):
    with TemporaryDirectory() as name:
        folder = Path(name)
        board = Board(folder)
        work, previous, summary = setup(board)
        if args.inventory:
            with args.inventory.open('x') as out:
                print(json.dumps(summary, indent=2), file=out)
            return
        require(summary == json.loads((HERE/'companions.json').read_bytes()), 'Different frontier')
        if args.case:
            e, j = args.case
            require(any(row['mark'] == e and j in row['representatives'] for row in summary['cases']),
                    'Choose an outstanding mark and one of its listed representatives')
            binary = grouped_binary(folder)
            line = subprocess.check_output([binary, board.path, str(j)], input=previous[e], text=True)
            if line.startswith('COVER '):
                _, mark, *axes = line.split()
                axes = list(map(int, axes))
                family = [board.maximum[0], board.other[e], board.other[j],
                          *zip(axes[::2], axes[1::2], strict=True)]
                from single import ROWS
                require(int(mark) == j and len(family) <= 14 and covered_rows(family) == list(ROWS),
                        'Malformed witness')
                print(json.dumps(dict(cover=family)))
            else:
                require(line.startswith(f'BRANCH_EXCLUDED {j} '), 'Unexpected solver result')
                print(e, line.strip())
            return
        expected = None
        if not args.generate:
            rows = (HERE/'companions.tsv').read_text().splitlines()
            expected = {int(row.split()[0]): row for row in rows}
            require(len(rows) == len(work) and work.keys() == expected.keys(), 'Missing decisions')
            for e, job in work.items():
                data = expected[e].split()
                if e in ORDINARY:
                    require(data[1:3] == ['EXCLUDED', '0'] and
                            list(map(int, data[3:7])) == [e, *job[-3:]], 'Bad direct search input')
                else:
                    require(data[1] == 'EXCLUDED' and list(map(int, data[2:4])) == list(job[1:]),
                            'Bad grouped search input')
        if args.audit_only:
            print('Single maximum, five direct decisions, all search inputs and branch lists verified.')
            return
        current, grouped = build(folder), grouped_binary(folder)

        def check(e):
            job = work[e]
            if e in ORDINARY:
                result = solve(board, current, (0, e), job)
            else:
                result = subprocess.check_output([grouped, board.path], input=job[0], text=True).strip()
                require(result.startswith(f'EXCLUDED {job[1]} {job[2]} '), result)
            require(result.startswith('EXCLUDED '), result)
            line = f'{e} {result}'
            if expected is not None:
                require(expected[e] == line, f'Different decision or counters: {line}')
            print(line, flush=True)
            return e, line

        order = [6, 144, 151, 127, 1265, 116, 124, 1264, 2392] + ORDINARY[1:]
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            results = dict(workers.map(check, order))
        require(results.keys() == work.keys(), 'Incomplete result')
        if args.generate:
            with args.generate.open('x') as out:
                for e in work:
                    print(results[e], file=out)
        print('Eleven full exclusions and five restricted exclusions reproduced.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--inventory', type=Path)
    mode.add_argument('--generate', type=Path)
    mode.add_argument('--audit-only', action='store_true')
    mode.add_argument('--case', nargs=2, type=int, metavar=('FIRST', 'SECOND'))
    p.add_argument('--jobs', type=int, default=1)
    args = p.parse_args()
    require(args.jobs >= 1, 'Need a positive worker count')
    run(args)
