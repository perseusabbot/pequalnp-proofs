"""Check the common-member constraints for a pair of fivefold cells."""
from hashlib import sha256
from itertools import combinations
import gzip
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'checkpoint-148'))
from multiplicity import Board, catalog, bits, crossed, require


def image(g, cell):
    r, c = cell
    x, y = sorted((g[r], g[21+c]))
    return x, y-21


def certify(raw, mat, through, total, moves, todo):
    fixed, limit, price, weights = raw
    require(len(fixed) <= 2 and fixed == sorted(set(fixed)) and
            all(type(j) is int and 0 <= j < 168 for j in fixed), 'Invalid maximum subset')
    require(type(limit) is int and 0 <= limit <= 2-len(fixed) and
            type(price) is int and 0 <= price <= 10**8, 'Invalid maximum allowance')
    require(len(weights) == 336 and all(type(x) is int and 0 <= x <= 10**8 for x in weights),
            'Invalid weight vector')
    # The last 168 rows of the incidence matrix are the maximum rectangles.
    loads = mat @ np.array(weights, dtype=np.int64)
    need = list(total)
    for j in fixed:
        require(loads[25067+j] == 0, 'Covered cell has positive weight')
        need[through[25067+j]] -= 1
    require(min(need) >= 0, 'Unnecessary certificate for impossible counts')
    if limit:
        loads[25067:] -= price
    else:
        loads[25067:] = 0
    cap = [max(0, int(loads[through == j].max(initial=0))) for j in range(3)]
    margin = sum(weights) - sum(n*c for n, c in zip(need, cap)) - limit*price
    require(margin > 0, 'Weight inequality is not strict')

    orbit = {tuple(sorted(m[j] for j in fixed)) for m in moves}
    require(tuple(fixed) in orbit, 'Missing representative')
    # A certificate extends to every allowed set containing an image of
    # its fixed maxima, provided at most limit further maxima are used.
    for ids in orbit:
        for extra in range(limit+1):
            for other in combinations(range(168), extra):
                if not set(ids).intersection(other):
                    todo.discard(tuple(sorted(ids + other)))
    return margin


def audit(board, packet):
    mat = catalog(board)
    first = (0, 1)
    require({image(g, first) for g in board.group} == set(board.cells), 'Incomplete center orbit')
    sym = [g for g in board.group if image(g, first) == first]
    others = {cell for cell in board.cells if cell != first and not crossed(*cell)}
    labels = [tuple(bits(a | (b << 21))) for a, b in board.maximum]
    index = {a | (b << 21): j for j, (a, b) in enumerate(board.maximum)}
    cases = {}
    for row in packet:
        key = tuple(row['second']), row['t']
        require(key not in cases, 'Duplicate pair case')
        cases[key] = row['certs']
    report = []
    for second in [(0, 2), (3, 4), (8, 2)]:
        orbit = {image(g, second) for g in sym}
        require(second in orbit and orbit <= others, 'Invalid second-cell orbit')
        others -= orbit
        stabilizer = [g for g in board.group if {image(g, first), image(g, second)} == {first, second}]
        moves = [[index[sum(1 << g[u] for u in lab)] for lab in labels] for g in stabilizer]
        require(all(sorted(m) == list(range(168)) for m in moves), 'Invalid maximum images')
        columns = [board.cell_ids[first], board.cell_ids[second]]
        through = np.asarray(mat[:, columns].sum(axis=1)).ravel()
        common = {}
        for t in ([0, 1] if second[0] == 0 else [0, 1, 5]):
            total = [4+t, 10-2*t, t]
            todo = set()
            for m in range(3):
                for ids in combinations(range(168), m):
                    hits = [through[25067+j] for j in ids]
                    if all(hits.count(j) <= total[j] for j in range(3)):
                        todo.add(ids)
            size = len(todo)
            margins = [certify(raw, mat, through, total, moves, todo) for raw in cases.pop((second,t))]
            require(not todo and margins, 'Missing maximum configurations')
            common[t] = dict(maximum_choices=size, certificates=len(margins), minimum_margin=min(margins))
        report.append(dict(second=second, orbit=len(orbit), stabilizer=len(moves), excluded=common))
    require(not others and not cases, 'Missing or extra cases')
    return dict(first=first, pair_classes=report,
                certificates=sum(v['certificates'] for row in report for v in row['excluded'].values()))


if __name__ == '__main__':
    data = (HERE/'five-pair-weights.json.gz').read_bytes()
    with TemporaryDirectory() as tmp:
        result = audit(Board(Path(tmp)), json.loads(gzip.decompress(data)))
    result['weight_sha256'] = sha256(data).hexdigest()
    print(json.dumps(result, indent=2))
