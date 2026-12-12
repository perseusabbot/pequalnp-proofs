"""Check local multiplicity bounds for exactly fourteen rectangles and at most two maxima."""
from collections import Counter
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np
from scipy.sparse import vstack

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'checkpoint-142'))
from frontier import Board, ROWS, bits, require
from frontier_filter import sparse


def catalog(board):
    square = np.zeros((168, 336), dtype=np.int64)
    for i, (a, b) in enumerate(board.maximum):
        for r in bits(a):
            for c in bits(b):
                square[i, board.cell_ids[r, c]] = 1
    return vstack((sparse(board), square), format='csr')


def crossed(r, c):
    return 2 - (ROWS[0] >> c & 1) - (ROWS[r] >> 1 & 1)


def single(board, mat):
    # Fix (0,1). On cells sharing neither coordinate, weight a cell by
    # 7 if exactly one cross is forbidden and 2 if both crosses are legal.
    w = np.array([0 if r == 0 or c == 1 else [2, 7, 0][crossed(r, c)]
                  for r, c in board.cells], dtype=np.int64)
    require(Counter(w) == {0: 51, 2: 165, 7: 120} and int(w.sum()) == 1170,
            'Wrong single-cell demand')
    load = mat @ w + 90 * mat[:, [0]].toarray().ravel()
    cap = np.array([126]*25067 + [144]*168)
    require(np.all(load <= cap) and 12*126 + 2*144 == w.sum() + 7*90, 'Capacity violation')
    # Equality forces two maxima and a partition of the positive-weight cells.
    tight = np.flatnonzero(load == cap)
    positive = [int(i) for i in np.flatnonzero(w)]
    sets = [sum(1 << int(u) for u in mat.indices[mat.indptr[j]:mat.indptr[j+1]] if w[u])
            for j in tight]
    require(all(sets), 'Unexpected empty tight support')
    covering = [sum(1 << j for j, s in enumerate(sets) if s >> i & 1) for i in positive]
    disjoint = [sum(1 << j for j, s in enumerate(sets) if not s & t) for t in sets]
    starts = [j for j, idx in enumerate(tight) if idx >= 25067]
    visits = Counter()

    def exclude(available, used, depth):
        visits[depth] += 1
        left = [covering[j] & available for j, u in enumerate(positive) if not (used >> u & 1)]
        require(left, 'An exact partition survived')
        for i in bits(min(left, key=int.bit_count)):
            exclude(available & disjoint[i], used | sets[i], depth+1)

    require(len(starts) == 90 and len(tight) == 770, 'Wrong tight family')
    for j in starts:
        exclude(disjoint[j], sets[j], 1)
    return dict(tight=len(tight), tight_maxima=len(starts), positive=len(positive),
                states_by_depth=sorted(visits.items()), upper_bound=6)


def audit(board):
    mat = catalog(board)
    require(board.cells[0] == (0, 1), 'Unexpected distinguished entry')

    def image(g, u):
        r, c = u
        a, b = sorted((g[r], g[21+c]))
        return board.cell_ids[a, b-21]

    fixed = board.cells[0]
    require({image(g, fixed) for g in board.group} == set(range(336)), 'Incomplete cell orbit')
    sym = [g for g in board.group if image(g, fixed) == 0]
    todo = {j for j, (r, c) in enumerate(board.cells) if r != 0 and c != 1}
    pairs = []
    for case in json.loads((HERE/'pair-weights.json').read_text()):
        cell = tuple(case['second'])
        v = board.cell_ids[cell]
        orbit = {image(g, cell) for g in sym}
        count = crossed(*cell)
        require(v in orbit and orbit <= todo and all(crossed(*board.cells[u]) == count for u in orbit),
                'Wrong second-cell orbit')
        todo -= orbit
        raw, unit = case['weights'], case['unit']
        require(len(raw) == 336 and all(type(x) is int and 0 <= x <= 10**6 for x in [*raw, unit])
                and unit > 0, 'Invalid weights')
        weights = np.array(raw, dtype=np.int64)
        weights[[0, v]] += unit
        load = mat @ weights
        a = int(load[:25067].max())
        b = max(a, int(load[25067:].max()))
        total = sum(raw)
        bound = (12*a + 2*b - total)//unit
        require(bound == (9 if count else 11), 'Insufficient pair bound')
        pairs.append(dict(second=list(cell), orbit=len(orbit), forbidden_crossings=count,
                          unit=unit, demand=total, ordinary_cap=a, maximum_cap=b, upper_bound=bound))
    require(not todo, 'Unexamined pair')
    return dict(stabilizer=len(sym), single=single(board, mat), pairs=pairs)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        print(json.dumps(audit(Board(Path(tmp))), indent=2))
