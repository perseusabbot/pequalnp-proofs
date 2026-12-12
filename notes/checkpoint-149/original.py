"""Check lower-area cases on the original rectangles, without enlarging them."""
from itertools import combinations_with_replacement
import json

from tilt import contribution, histograms, require, survivors


def prices(d, f, loss, shift, tilt):
    area = sum(d)
    square = sum(x*x for x in d)
    budget = 6084*(3*area-672+2*f) - 279*square - 20*shift*area + 14*shift**2
    base = tilt*(square-16*area) - budget
    full = {}
    for r, w in histograms():
        if 28-r*w > loss:
            continue
        lo, hi = sum(d[:r])-16*r, sum(d[-r:])-16*r
        full[r, w] = min(contribution(r, w, shift, x) - tilt*w*x for x in range(lo, hi+1))
    # A proper subset has nonnegative cost before the tilt.
    require(tilt <= 0, 'Wrong sign for the relaxed area bound')
    return base, full, -tilt*(d[0]-16)


def margin(row, col, m, loss):
    a, p, x = row
    b, q, y = col
    # Each non-maximum shape contributes its deficit from 28.
    ordinary = {}
    for r, w in p:
        k = 28-r*w
        if k < 0:
            continue
        cost = p[r, w] + q[w, r]
        ordinary[k] = min(cost, ordinary.get(k, cost))
    maximum = {0: p[6, 6] + q[6, 6]}
    # Allow every sufficiently large area loss inside a maximal extension.
    for options, cap, threshold in [(maximum, 36, 6), (ordinary, 28, 4)]:
        for k in range(threshold, loss+1):
            cost = (x+y)*(cap-k)
            options[k] = min(cost, options.get(k, cost))
    dp = {0: a+b}
    for options in [maximum]*m + [ordinary]*(14-m):
        nxt = {}
        for prev, price in dp.items():
            for k, cost in options.items():
                if prev+k <= loss and (prev+k not in nxt or price+cost < nxt[prev+k]):
                    nxt[prev+k] = price+cost
        dp = nxt
    return dp[loss]


def check(m, f, cap):
    checked = 0
    results = []
    for area in range(336, cap+1):
        tested, kept = survivors(area, f)
        checked += tested
        if not kept:
            continue
        loss = 392+8*m-area
        shift, tilt = (294, -14) if area == 404 else ((10*area+7)//14, 0)
        options = [prices(d, f, loss, shift, tilt) for d, _ in kept]
        gaps = [margin(row, col, m, loss) for row, col in combinations_with_replacement(options, 2)]
        require(min(gaps) > 0, f'Joint profile at {area} has margin {min(gaps)}')
        results.append(dict(area=area, shift=shift, tilt=tilt, profiles=len(kept),
                            profile_pairs=len(gaps), smallest_margin=min(gaps)))
    return dict(members_fitting_maxima=m, tested_excess_pair_cap=f, area_through=cap,
                square_profiles=checked, surviving_areas=results)


def audit():
    for r, w in histograms():
        if (r, w) != (6, 6):
            require(r*w <= 28 and r*w-min(r, w) <= 24, 'Unexpected proper subrectangle area')
    return [check(0, 7, 392), check(1, 6, 398), check(2, 5, 404)]


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
