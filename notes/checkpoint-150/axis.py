"""Check the eight-member bound on each row or column of a fourteen-cover."""
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'checkpoint-148'))
from multiplicity import Board, ROWS, bits, catalog, require

ALL = (1 << 21)-1
F = ALL ^ ROWS[0]


def antichains():
    counts = Counter()
    # Five incomparable nonempty proper subsets of the positions missing row 0.
    for n in range(1, 6):
        for sets in combinations(range(1, (1 << n)-1), 5):
            if any(x & y in (x, y) for x, y in combinations(sets, 2)):
                continue
            free = [k for k in range(n) if not any(y & ~x == 1 << k for x in sets for y in sets)]
            require(len(free) <= 2, 'More than two unconstrained positions')
            counts[n, len(free)] += 1
            if len(free) == 2:
                a, b = free
                require(n == 5 and all((x >> a & 1) == (x >> b & 1) for x in sets),
                        'Different forbidden columns')
                require(sum(x >> a & 1 for x in sets) in (2, 3), 'Unrecognized common size')
                for x in sets:
                    if not (x >> a & 1):
                        require(any(y & ~x == (1 << a | 1 << b) for y in sets), 'Unforced class')
    return [dict(missing=k, free=j, count=m) for (k, j), m in sorted(counts.items())]


def affine(boxes):
    rows = [ROWS[i] & ~F for i in range(1, 21)]
    forbidden = [sum(1 << i for i, r in enumerate(rows) if not (r >> c & 1))
                 for c in bits(ROWS[0])]
    require(len(forbidden) == 16 and all(x.bit_count() == 12 for x in rows)
            and all(x.bit_count() == 5 for x in forbidden)
            and all((x & y).bit_count() == 1 for x, y in combinations(forbidden, 2)),
            'Incorrect affine incidence')
    # For at most ten nonempty projections, test the trace inequality.
    tight = [set(), set()]
    for j, (r, c) in enumerate(boxes):
        a, d = r & ~1, c & ~F
        area = a.bit_count()*d.bit_count()
        maximum = int(j >= 25067)
        cap = 30 if maximum else 24
        require(area <= cap, 'Oversized affine projection')
        if area == cap:
            require(d.bit_count() <= (4 if r & 1 and not maximum else 6), 'Oversized width')
            tight[maximum].add((a, d))
    max_union = 0
    for col in bits(ROWS[0]):
        masks = [a for a, d in tight[0] | tight[1] if d >> col & 1]
        max_union = max(max_union, max((x | y).bit_count() for x in masks for y in masks))
    require(max_union < 15 and 6*3+4*7 < 16*3, 'Equality might cover every column')
    gaps = {}
    for area in range(240, 252):
        blocks, tail = divmod(area-240, 4)
        upper = 6*blocks + tail*(tail-1)//2
        sq = 20*144 + 25*(area-240)
        gap = 10*area**2 - (5184*(3*area-480+2*upper)-304*sq)
        require(gap > 0, 'Trace leaves a possible area')
        gaps[area] = gap
    return dict(trace_gaps=gaps, largest_column_union=max_union, total_width_cap=46)


def weight(raw):
    require(len(raw) == 336 and all(type(x) is int and 0 <= x <= 10**7 for x in raw),
            'Invalid weight')
    return np.array(raw, dtype=np.int64)


def unpack(board, boxes, n):
    # Fix the forbidden-column subset Q and transport pairs under its stabilizer.
    sym = [g for g in board.group if g[0] == 0]
    Q = sum(1 << v for v in list(bits(F))[:n])
    images = [sum(1 << (g[t+21]-21) for t in bits(Q)) for g in sym]
    require(set(images) == {sum(1 << j for j in t) for t in combinations(bits(F), n)},
            'Missing subset image')
    stab = [g for g, x in zip(sym, images) if x == Q]
    union = sum(1 << i for i, r in enumerate(ROWS) if r & Q == Q)
    choices = [j for j, (r, c) in enumerate(boxes) if not (r & 1) and c & F == Q and c != Q]
    todo = {(j, k) for j, k in combinations(choices, 2) if boxes[j][0] | boxes[k][0] == union}
    words = [r | (c << 21) for r, c in boxes]
    index = {x: i for i, x in enumerate(words)}
    labels = {j: tuple(bits(words[j])) for j in choices}
    while todo:
        first = min(todo)
        orbit, fixed = set(), []
        for g in stab:
            image = tuple(sorted(index[sum(1 << g[t] for t in labels[j])] for j in first))
            orbit.add(image)
            if image == first:
                fixed.append(g)
        require(first in orbit and orbit <= todo, 'Incomplete pair transport')
        todo -= orbit
        yield first, len(orbit), fixed


def maximum_pairs(boxes, large, sym):
    lookup = {r | (c << 21): j for j in large for r, c in [boxes[j]]}
    acts = [{j: lookup[sum(1 << g[t] for t in bits(v))] for v, j in lookup.items()} for g in sym]
    todo = set(combinations(large, 2))
    while todo:
        j, k = min(todo)
        orbit = {tuple(sorted((a[j], a[k]))) for a in acts}
        require((j, k) in orbit and orbit <= todo, 'Incomplete maximum-pair transport')
        todo -= orbit
        yield j, k, len(orbit)


def filter_pool(mat, ordinary, cells, w):
    # Each of seven remaining positions must bring enough area and weight
    # to meet both targets even when six others attain the entire capacity.
    sub = mat[ordinary][:, np.flatnonzero(cells)].tocsr()
    live = np.flatnonzero(cells)
    cost = sub @ w[live]
    sizes = np.diff(sub.indptr)
    keep = np.arange(len(ordinary))
    while len(keep):
        ok = ((sizes[keep] > 0) & (sizes[keep] + 6*max(sizes[keep]) >= len(live))
              & (cost[keep] + 6*max(cost[keep]) >= int(w[live].sum())))
        if ok.all():
            break
        keep = keep[ok]
    if not len(keep) or not (sub[keep].sum(axis=0) > 0).all():
        return None
    return sub[keep], live


def audit(board, packet):
    require({g[0] for g in board.group} == set(range(42)), 'Axis transitivity failed')
    boxes = board.other + board.maximum
    mat = catalog(board).tocsr()
    active = np.array([r != 0 and not (F >> c & 1) for r, c in board.cells])
    ordinary = [j for j, (r, c) in enumerate(board.other) if r & 1]
    large = [25067+j for j, (r, c) in enumerate(board.maximum) if r & 1]
    require(len(ordinary) == 6247 and len(large) == 48, 'Wrong central pool')
    records = list(reversed(packet))
    report = []
    for n in (2, 3):
        for pair, mass, fixed in unpack(board, boxes, n):
            size, ids, raw, finals = records.pop()
            require(size == n and tuple(ids) == pair, 'Wrong pair record')
            holes = active & (np.asarray(mat[list(pair)].sum(axis=0)).ravel() == 0)
            w = weight(raw)*holes
            loads = mat @ w
            demand, small = int(w.sum()), int(loads[ordinary].max())
            peak = max(small, int(loads[large].max()))
            margin = demand-8*small-peak
            require(margin > 0, 'Fewer than two maxima survived')
            row = dict(size=n, pair=pair, orbit=mass, one_maximum_margin=margin,
                       two_maximum_margin=demand-7*small-2*peak)
            if row['two_maximum_margin'] <= 0:
                pending = list(reversed(finals))
                gaps = []
                count = Counter()
                for j, k, orbit_size in maximum_pairs(boxes, large, fixed):
                    cells = holes & (np.asarray(mat[[j, k]].sum(axis=0)).ravel() == 0)
                    if cells.sum() > 7*24 or w[cells].sum() > 7*small:
                        count['capacity'] += orbit_size
                        continue
                    result = filter_pool(mat, ordinary, cells, w)
                    if result is None:
                        count['filter'] += orbit_size
                        continue
                    t, u, new = pending.pop()
                    require((t, u) == (j, k), 'Wrong final pair')
                    sub, live = result
                    v = weight(new)[live]
                    gap = int(v.sum()) - 7*int((sub @ v).max())
                    require(gap > 0, 'Insufficient final margin')
                    gaps.append(gap)
                    count['new_weight'] += orbit_size
                require(sum(count.values()) == 1128 and not pending, 'Incomplete maximum checks')
                row.update(excluded_pairs=dict(count), final_margins=gaps)
            else:
                require(not finals, 'Unexpected final weights')
            report.append(row)
    require(not records, 'Unexpected additional records')
    return dict(antichain_counts=antichains(), affine=affine(boxes), paired_cases=report)


if __name__ == '__main__':
    raw = (HERE/'axis-weights.json.gz').read_bytes()
    with TemporaryDirectory() as directory:
        checks = audit(Board(Path(directory)), json.loads(gzip.decompress(raw)))
    print(json.dumps(dict(weight_sha256=sha256(raw).hexdigest(), **checks), indent=2))
