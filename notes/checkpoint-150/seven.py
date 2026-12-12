"""Integer checks for the seven-member bound on all rows and columns."""
from collections import Counter
from itertools import permutations, combinations
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from axis import ALL, Board, F, ROWS, bits, require
from eight import families


FIVE = list(bits(F))
CLASSES = [sum(1 << i for i in range(1, 21) if not ROWS[i] >> j & 1)
           for j in FIVE]


def subgroup(board):
    require({g[0] for g in board.group} == set(range(42)), 'Missing axes')
    images = {tuple(g[j+21]-21 for j in FIVE) for g in board.group if g[0] == 0}
    require(images == set(permutations(FIVE)), 'Cannot reorder the five columns')
    require(all(x.bit_count() == 4 for x in CLASSES) and sum(CLASSES) == ALL-1
            and all(x & y == 0 for x, y in combinations(CLASSES, 2)), 'Not a partition')
    affine = [sum(1 << i for i in range(1, 21) if not ROWS[i] >> j & 1)
              for j in bits(ALL ^ F)]
    require(len(affine) == 16 and all(x.bit_count() == 5 for x in affine)
            and all((x & y).bit_count() == 1 for x, y in combinations(affine, 2))
            and all((x & c).bit_count() == 1 for x in affine for c in CLASSES),
            'Wrong affine incidence')


def collect(boxes):
    # Projected row mask, projected column mask, area less six per maximum,
    # maximum indicator. Key the positions missing row 0 by their columns in F.
    groups = {i: [] for i in range(1, 31)}
    central = []
    for j, (r, c) in enumerate(boxes):
        a, b = r & ~1, c & ~F
        m = int(j >= 25067)
        adjusted = a.bit_count()*b.bit_count() - 6*m
        require(adjusted <= 24, 'Area cap failed')
        row = a, b, adjusted, m
        if r & 1:
            require(not c & F, 'Forbidden column')
            central.append(row)
        else:
            q = sum(1 << t for t, v in enumerate(FIVE) if c >> v & 1)
            require(q in groups, 'Invalid position')
            groups[q].append(row)
    tight = {(a.bit_count(), b.bit_count(), m) for a, b, w, m in central if w == 24}
    require(tight == {(5, 6, 1), (6, 4, 0), (8, 3, 0)}, 'Unexpected central shapes')
    return groups, central


def classify(groups):
    caps = {q: max(item[2] for item in group) for q, group in groups.items()}
    counts = Counter()
    upper = Counter()
    four = []
    redundant = set()
    for n in range(1, 7):
        for sets in families((), list(range(1, 2**n-1))):
            q = [sum(1 << i for i, x in enumerate(sets) if x >> j & 1) for j in range(n)]
            if 0 in q or 31 in q:
                continue
            differences = {x & ~y for x, y in permutations(sets, 2)}
            free = [j for j in range(n) if 1 << j not in differences]
            key = n, len(free)
            counts[key] += 1
            if n == 6 and len(free) == 4:
                if sets in redundant:
                    continue
                for pi in permutations(range(n)):
                    redundant.add(tuple(sorted(sum(1 << pi[t] for t in bits(x)) for x in sets)))
                four.append((sets, q, free))
            else:
                k = 14-n+len(free)
                area = 6+24*(14-n)+sum(caps[q[j]] for j in free)
                require(11*(area-240) < 60*(16-k), 'Initial bound failed')
                upper[key] = max(upper[key], area)
    require(len(four) == 6 and len(redundant) == counts[6, 4], 'Incomplete four-position classes')
    data = [dict(missing=n, free=f, count=c, area_cap=upper.get((n, f)))
            for (n, f), c in sorted(counts.items())]
    return data, four


def candidates(groups, sets, q, free):
    # Every row of class i must be covered at each forbidden column j != i.
    # Collect these requirements when all positions in the difference are free.
    demands = {}
    for i, j in permutations(range(5), 2):
        key = tuple(s for s, t in enumerate(free) if (sets[j] & ~sets[i]) >> t & 1)
        if len(key) == (sets[j] & ~sets[i]).bit_count():
            demands[key] = demands.get(key, 0) | CLASSES[i]
    require(all(len(key) in (2, 4) for key in demands), 'Unexpected requirement size')
    require(max(row[2] for t in free for row in groups[q[t]]) <= 21, "Check the free area cap")
    require(11*(198+3*max(max(row[2] for row in groups[q[t]]) for t in free)-240) < 300,
            'An empty projection needs testing')
    arrays = [np.array([row for row in groups[q[t]] if row[1]], dtype=np.int64) for t in free]
    relations = {}
    for key, need in demands.items():
        if len(key) == 2:
            i, j = key
            ok = ((arrays[i][:, 0, None] | arrays[j][None, :, 0]) & need) == need
            relations[i, j] = ok
            relations[j, i] = ok.T

    # Split into two disjoint constrained pairs. A join retains only assignments
    # reaching adjusted area 64 and using at most one maximum in total.
    a, b, c, d = next(t for t in permutations(range(4))
                      if t[:2] in relations and t[2:] in relations)

    def pairs(i, j):
        u, v = np.nonzero(relations[i, j])
        return u, v, arrays[i][u, 2]+arrays[j][v, 2], arrays[i][u, 3]+arrays[j][v, 3]

    p, r, weight, count = pairs(a, b)
    s, t, price, mass = pairs(c, d)
    top = price.max()
    for index in np.flatnonzero(weight+top >= 64):
        x, y = p[index], r[index]
        ok = (price+weight[index] >= 64) & (mass+count[index] <= 1)
        for u, h in [(a, x), (b, y)]:
            for v, k in [(c, s), (d, t)]:
                if (u, v) in relations:
                    ok &= relations[u, v][h, k]
        for j in np.flatnonzero(ok):
            terms = [arrays[a][x], arrays[b][y], arrays[c][s[j]], arrays[d][t[j]]]
            need = demands.get((0, 1, 2, 3), 0)
            if np.bitwise_or.reduce([v[0] for v in terms]) & need == need:
                yield [tuple(map(int, v)) for v in terms]


def column_check(groups, central):
    # Preclude height 8 from occurring with one outside square and the maximum.
    checked = 0
    for col in bits(ALL ^ F):
        point = 1 << col
        mask = sum(1 << i for i in range(1, 21) if ROWS[i] & point)
        squares = {x for group in groups.values() for x, y, _, _ in group
                   if x.bit_count() == y.bit_count() == 4 and y & point}
        high = [x for x, y, w, m in central if w == 24 and x.bit_count() == 8 and y & point]
        maximum = [x for x, y, w, m in central if w == 24 and m and y & point]
        require(all((x | y).bit_count() < 15 for x in high for y in high),
                'Two tall projections can cover a column')
        for x in high:
            for y in maximum:
                # 8+5+4 = 17 hits on 15 cells, so a single triple is necessary.
                if (x & y).bit_count() == 1:
                    required = (mask & ~(x | y)) | (x & y)
                    require(required not in squares, 'Viable 8, 5, 4 column')
                checked += 1
    return checked


def audit(board):
    subgroup(board)
    groups, central = collect(board.other + board.maximum)
    classes, four = classify(groups)
    tested = column_check(groups, central)
    report = []
    for sets, q, free in four:
        count = repeated = 0
        histogram = Counter()
        for terms in candidates(groups, sets, q, free):
            count += 1
            require(sum(item[2] for item in terms) == 64, 'Area exceeds 262')
            if any((a & x).bit_count() >= 2 and b & y for (a, b, _, _), (x, y, _, _)
                   in combinations(terms, 2)):
                repeated += 1
                continue
            require(all(a.bit_count() == b.bit_count() == 4 and not m for a, b, _, m in terms),
                    'Unexpected free shape')
            used = [sum(b >> c & 1 for _, b, _, _ in terms) for c in bits(ALL ^ F)]
            require(max(used) <= 2 and used.count(0) == used.count(2) != 6, 'Possible column profile')
            histogram[used.count(2)] += 1
        report.append(dict(masks=q, free=free, joined=count, repeat_conflict=repeated,
                           by_doubly_used_columns=dict(sorted(histogram.items()))))
    return dict(initial=classes, column_pairs=tested, cases=report)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        print(json.dumps(audit(Board(Path(tmp))), indent=2))
