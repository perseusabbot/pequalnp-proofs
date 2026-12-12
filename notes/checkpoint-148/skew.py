"""Exact profile and shape checks for the four bounds in skew.md."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'checkpoint-147'))
from catalog import ROWS, COLS, catalog

N = 21


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_catalog():
    for masks in (ROWS, COLS):
        require(len(masks) == N and all(x.bit_count() == 5 for x in masks)
                and all((x & y).bit_count() == 1 for x, y in combinations(masks, 2)),
                'Incidence parameters differ from those used in the Gram matrix')
    boxes = catalog()
    shapes = {tuple(sorted((r.bit_count(), c.bit_count()))) for r, c in boxes}
    require({(r, c) for r, c in shapes if r*c >= 27} == {(6, 6), (4, 7), (3, 9)},
            'Unexpected large maximal shape')
    maxima = [(r, c) for r, c in boxes if r.bit_count() == c.bit_count() == 6]
    require(len(boxes) == 25235 and len(maxima) == 168, 'Incorrect catalog size')
    require(all((r & s).bit_count() == (c & t).bit_count()
                for (r, c), (s, t) in combinations(maxima, 2)),
            'A maximum pair intersects in different numbers of rows and columns')


def sorted_rows(size, total, budget, lower=16):
    """Nondecreasing integer partitions with sum of squares at most budget."""
    if size == 0:
        if total == 0 and budget >= 0:
            yield ()
        return
    if total * total > size * budget:
        return
    for x in range(lower, total // size + 1):
        for tail in sorted_rows(size - 1, total - x, budget - x*x, x):
            yield (x,) + tail


def residue(x, y):
    return (10*(x-y) + 19) % 39 - 19


def survivors(area, pairs):
    # All budgets are scaled by fourteen to avoid fractions.
    limit = 14*6084*(3*area - 672 + 2*pairs) - 100*area**2
    total = 0
    keep = []
    for d in sorted_rows(N, area, limit // (14*279)):
        total += 1
        skew = sum(residue(x, y)**2 for x, y in combinations(d, 2))
        slack = limit - 14*279*sum(x*x for x in d) - 7*skew
        if slack >= 0:
            keep.append((d, slack))
    return total, keep


def correction(d, c):
    """Lower bound on the skew cost of correcting the minimum rows' residue sums."""
    j = d.count(d[0])
    target = j * (5*d[0] - sum((10*(d[0]-y) + 19)//39 for y in d))
    # Each minimum row sees five distinct columns.
    low = j*sum(c[:5])
    high = j*sum(c[-5:])
    if low <= target <= high:
        return 0
    amount = max(low - target, target - high)
    sign = 1 if low > target else -1
    prices = sorted(39**2 + 78*sign*residue(x, y) for x in d[:j] for y in d[j:])
    # Second and later steps cost >= 3081, above every first price (<= 3003).
    return 7*(sum(prices[:amount]) + 3081*max(0, amount - len(prices)))


def reject_by_shape(maxima, area, d, c):
    """Check the final contradictions in skew.md on the surviving joint profiles."""
    require(d == c, 'Expected identical sorted profiles on the two axes')
    if maxima == 1:
        require(area in (399, 400), 'Unexpected area for a single maximum')
        # At area 399 orient the one exceptional 3 by 9 to touch only three rows.
        touched = 3 if area == 399 else 0
        sums = {6 + 4*a + 7*b for a in range(14) for b in range(14-a)}
        require(touched + sum(x in sums for x in d) < 6,
                'Six rows of a maximum could have admissible totals')
        return 'too few rows can meet the single maximum'
    require(maxima == 3 and area == 416 and d == (16,) + (20,)*20,
            'Unexpected surviving degree profile')
    # u width-four, v width-seven, w width-six memberships at a label.
    possibilities = {(v, w) for u, v, w in product(range(12), range(12), range(4))
                     if 4*u + 7*v + 6*w in d}
    require(possibilities == {(0, 0), (2, 1), (0, 2)}, 'Unexpected local membership')
    # Equal pair intersections and no triple give equal counts of single memberships.
    require(all(2*r != 2*(11-r) for r in range(12)), 'Equal counts are possible')
    return 'the eleven area-28 rectangles cannot split equally by orientation'


def audit():
    check_catalog()
    results = []
    for maxima, pairs in enumerate([6, 5, 4, 3]):
        bound = 28*14 + 8*maxima
        result = dict(maxima=maxima, area_cap=bound, tested_excess_pair_cap=pairs,
                      profiles=0, residue_survivors=[], correction_tests=[], by_shape=[])
        for area in range(336, bound+1):
            tested, kept = survivors(area, pairs)
            result['profiles'] += tested
            result['residue_survivors'].extend(
                dict(area=area, totals=sorted(Counter(d).items()), slack_times_14=slack)
                for d, slack in kept)
            for (d, slack), (c, other_slack) in product(kept, repeat=2):
                cost = correction(d, c)
                result['correction_tests'].append(dict(area=area, row_min=d[0], column_min=c[0],
                                                       cost_times_14=cost, slack_times_14=slack))
                if cost > slack or correction(c, d) > other_slack:
                    continue
                reason = reject_by_shape(maxima, area, d, c)
                result['by_shape'].append(dict(area=area, totals=sorted(Counter(d).items()),
                                               reason=reason))
        results.append(result)
    require([len(r['by_shape']) for r in results] == [0, 2, 0, 1],
            'Unexpected joint profile count')
    return results


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
