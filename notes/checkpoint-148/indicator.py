"""Exact rectangle-indicator bound. Run with Python 3 from this checkpoint."""
from functools import lru_cache
from itertools import combinations_with_replacement
import json

from skew import ROWS, COLS, catalog, require, survivors


@lru_cache(None)
def histograms():
    """For height r and width w tabulate |R intersect allowed rows of q|."""
    hist = {}
    for rows, cols in catalog():
        for mask, other, forbidden in [(rows, cols, COLS), (cols, rows, ROWS)]:
            r, w = mask.bit_count(), other.bit_count()
            values = tuple((mask & ~line).bit_count() for line in forbidden)
            counts = tuple(values.count(i) for i in range(r + 1))
            require(hist.setdefault((r, w), counts) == counts, 'Histogram varies by mask')
    require({r*w for r, w in hist} == {16, 24, 25, 27, 28, 36},
            'Unexpected area in the maximal catalog')
    return hist


@lru_cache(None)
def contribution(r, w, a, x):
    """Round a lower bound down to a whole number for a rectangle with x excess hits."""
    b = 156 - a
    constant = b*b*r + 8*b*r*r + 336*r*r + 120*r*x - 279*x*x
    # Increasing marginal costs permit independent minimization over integer columns.
    prices = sorted(6084*(2*k + 1) + 2*b*(39*i - 29*r)
                    for i, count in enumerate(histograms()[r, w])
                    for _ in range(count) for k in range(x))
    return w * (constant + sum(prices[:x])) // (16*r + x)


def bounds(d, f, a, loss):
    area = sum(d)
    budget = (6084*(3*area - 672 + 2*f) - 279*sum(x*x for x in d)
              - 20*a*area + 14*a*a)
    costs = {}
    for r, w in histograms():
        if 28 - r*w > loss:
            continue
        lo, hi = sum(d[:r]) - 16*r, sum(d[-r:]) - 16*r
        costs[r, w] = min(contribution(r, w, a, x) for x in range(lo, hi + 1))
    return costs, budget


def margin(row, col, maxima, loss):
    """Minimum lower bound over all shapes, minus the combined upper bound."""
    p, u = row
    q, v = col
    prices = {}
    for (r, w), value in p.items():
        cost = value + q[w, r]
        area = r*w
        prices[area] = min(cost, prices.get(area, cost))
    # Start with all maxima. Each other position adds its deficit from area 28.
    dp = {0: maxima * prices[36]}
    for _ in range(14 - maxima):
        nxt = {}
        for deficit, prev in dp.items():
            for area, price in prices.items():
                k = deficit + 28 - area
                if area <= 28 and k <= loss:
                    nxt[k] = min(nxt.get(k, prev + price), prev + price)
        dp = nxt
    require(loss in dp, 'No shape decomposition at this area')
    return dp[loss] - u - v


def audit():
    results = []
    for m, cap, f in [(0, 392, 7), (1, 398, 6), (2, 404, 5)]:
        result = dict(maxima=m, area_cap=cap, tested_excess_pair_cap=f, profiles=0,
                      residue_survivors=0, remaining_areas=[])
        for area in range(336, cap + 1):
            tested, kept = survivors(area, f)
            result['profiles'] += tested
            result['residue_survivors'] += len(kept)
            if not kept:
                continue
            loss = 392 + 8*m - area
            a = (10*area + 7) // 14
            options = [bounds(d, f, a, loss) for d, _ in kept]
            gaps = [margin(row, col, m, loss)
                    for row, col in combinations_with_replacement(options, 2)]
            require(min(gaps) > 0, 'The indicator bound admits a joint profile')
            result['remaining_areas'].append(dict(area=area, shift=a, profiles=len(kept),
                                                   unordered_pairs=len(gaps),
                                                   smallest_margin=min(gaps)))
        results.append(result)
    return results


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
