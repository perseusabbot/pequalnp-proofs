"""Check the excess-pair bounds at areas 399, 405 and 406 with exact integers."""
from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'checkpoint-148'))
from indicator import contribution, histograms, require, survivors


SHIFT = 294
TILTS = range(-24, 1, 2)


def oriented_shapes(area, maxima):
    """Enumerate all oriented shape multisets with the given total area."""
    catalog = histograms()
    require((6, 6) in catalog and all(r*w <= 28 or (r, w) == (6, 6) for r, w in catalog),
            'Unexpected maximum shape')
    loss = 392 + 8*maxima - area
    ordinary = sorted((r, w) for r, w in catalog if 0 <= 28-r*w <= loss)
    for shapes in combinations_with_replacement(ordinary, 14-maxima):
        if sum(r*w for r, w in shapes) + 36*maxima == area:
            yield Counter(shapes + ((6, 6),)*maxima)


def estimates(d, f, shapes):
    """For a single sorted profile, precompute the bounds at each tilt."""
    area = sum(d)
    square = sum(v*v for v in d)
    budget = 6084*(3*area - 672 + 2*f) - 279*square - 20*SHIFT*area + 14*SHIFT**2
    # Sum over the fourteen rectangles of width times excess on their rows.
    weighted_excess = square - 16*area
    costs = {}
    for r, w in shapes:
        lo = sum(d[:r]) - 16*r
        hi = sum(d[-r:]) - 16*r
        costs[r, w] = [(x, contribution(r, w, SHIFT, x)) for x in range(lo, hi+1)]
    return [(t*weighted_excess - budget,
             {(r, w): min(price - t*w*x for x, price in values)
              for (r, w), values in costs.items()})
            for t in TILTS]


def worst_margin(counts, tables):
    """Choose the best tilt per profile, then take the weakest bound over profiles."""
    return min(max(base + sum(n*costs[shape] for shape, n in counts.items())
                   for base, costs in table)
               for table in tables)


def check(area, maxima, cap):
    tested, kept = survivors(area, cap)
    multisets = list(oriented_shapes(area, maxima))
    used = {shape for counts in multisets for shape in counts}
    require(kept and used and used == {(w, r) for r, w in used}, 'Incomplete inventory')
    tables = [estimates(d, cap, used) for d, _ in kept]
    margins = []
    for counts in multisets:
        transpose = {(w, r): n for (r, w), n in counts.items()}
        row = worst_margin(counts, tables)
        col = worst_margin(transpose, tables)
        margins.append(row + col)
    require(min(margins) > 0, 'A shape multiset survives')
    return dict(area=area, maxima=maxima, tested_excess_pair_cap=cap,
                square_profiles=tested, residue_profiles=len(kept),
                oriented_multisets=len(multisets), minimum_margin=min(margins))


def audit():
    return dict(shift=SHIFT, tilts=list(TILTS),
                checks=[check(399, 1, 6), check(405, 2, 5), check(406, 2, 5)])


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
