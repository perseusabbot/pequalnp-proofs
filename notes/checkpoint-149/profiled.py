"""Exact indicator bounds at the last three areas. See profiled.md."""
from functools import cache
from itertools import combinations
import json

from tilt import histograms, require, survivors
from skew import catalog, check_catalog


# With G = 10 J - 38 N, G^T G = 5776 I - 256 J.
PRICES = {3: 40, 4: 34, 6: 51, 7: 144, 9: 100}


@cache
def lower(r, w, shift, x):
    """Minimum squared norm, then price the extra memberships in width seven."""
    b = 152 - shift
    inc = sorted(5776*(2*k+1) + 2*b*(38*i-28*r)
                 for i, count in enumerate(histograms()[r, w])
                 for _ in range(count) for k in range(x))
    norm = (b*b*r + 16*b*r*r + 1344*r*r + 320*r*x - 256*x*x + sum(inc[:x]))
    weight = 14 if w == 7 else w
    # At most four width-seven memberships per row (checked on every profile).
    return min(weight*norm // (16*r+x+7*y) + PRICES[w]*y for y in range(4*r+1))


@cache
def costs(r, w, shift, lo, hi, count):
    """Min-plus convolution on the sum of the x values of this shape."""
    if not count:
        return {0: 0}
    out = {}
    for prev, value in costs(r, w, shift, lo, hi, count-1).items():
        for x in range(lo, hi+1):
            candidate = value + lower(r, w, shift, x)
            if prev+x not in out or candidate < out[prev+x]:
                out[prev+x] = candidate
    return out


@cache
def options(d, m, s):
    """One row, where s is the width of the optional area-27 rectangle."""
    out = []
    for h in range(2 if s else 1):
        for c in range(m+1):
            for v in range(d//7+1):
                u, rem = divmod(d - s*h - 6*c - 7*v, 4)
                if u < 0 or rem:
                    continue
                penalty = v*(PRICES[4]*u + PRICES[7]*v + PRICES[6]*c + PRICES.get(s, 0)*h)
                out.append((v, c, h, penalty))
    return out


def summaries(d, m, s, height):
    # Key = rows in both maxima, total memberships of widths 6, 7 and s,
    # then the corresponding sums of x. Keep the largest possible penalty.
    dp = {(0, 0, 0, 0, 0, 0, 0): 0}
    for i, value in enumerate(d):
        left = 20-i
        next_dp = {}
        for v, c, h, penalty in options(value, m, s):
            q = value-16
            for (t, z, k, a, j, l, p), prev in dp.items():
                if t+(c == 2) > 3 or not 6*m-m*left <= z+c <= 6*m or not height-left <= a+h <= height:
                    continue
                key = t+(c == 2), z+c, k+v, a+h, j+q*c, l+q*v, p+q*h
                if prev+penalty > next_dp.get(key, -1):
                    next_dp[key] = prev+penalty
        dp = next_dp
    for (t, z, k, a, j, l, p), penalty in dp.items():
        require(z == 6*m and a == height, 'Wrong membership totals')
        if k % 4 or k//4 > 14-m-bool(s):
            continue
        yield t, k//4, j, l, p, penalty


def bounds(area, m, f, kept, s):
    shift = (10*area+7)//14+1
    height = 27//s if s else 0
    result = {}
    for d, _ in kept:
        require(d[-1]//7 <= 4, 'Increase the range of y')
        square = sum(x*x for x in d)
        budget = 5776*(3*area-672+2*f) - 256*square - 20*shift*area + 14*shift**2
        for t, n, j, l, p, penalty in summaries(d, m, s, height):
            other, rem = divmod(square - 16*area - 6*j - 7*l - s*p, 4)
            require(rem == 0 and other >= 0, 'Incorrect excess sum')
            shapes = [(4, 7, n, l), (6, 6, m, j), (7, 4, 14-m-bool(s)-n, other)]
            if s:
                shapes.append((height, s, 1, p))
            gap = -budget-penalty
            for r, w, count, total in shapes:
                lo, hi = sum(d[:r])-16*r, sum(d[-r:])-16*r
                cost = costs(r, w, shift, lo, hi, count).get(total)
                if cost is None:
                    break
                gap += cost
            else:
                if (t, n) not in result or gap < result[t, n]:
                    result[t, n] = gap
    return result


def check(area, m, f):
    tested, kept = survivors(area, f)
    loss = 392+8*m-area
    require(loss in (0, 1), 'Unexpected area loss')
    # For loss one put the unique area-27 shape in the 9 x 3 orientation,
    # interchanging rows and columns when needed.
    row = bounds(area, m, f, kept, 3 if loss else 0)
    col = bounds(area, m, f, kept, 9) if loss else row
    tests = []
    for t in ((0, 1, 2, 3) if m == 2 else (0,)):
        margins = {}
        for n in range(15-m-loss):
            k = 14-m-loss-n
            if (t, n) in row and (t, k) in col:
                margins[n] = row[t, n] + col[t, k]
        require(margins and min(margins.values()) > 0, f'Joint profile survives: {margins}')
        tests.append(dict(common_rows=t, margins_by_number_of_width_seven=margins,
                          smallest_margin=min(margins.values())))
    return dict(area=area, maxima=m, tested_excess_pair_cap=f, square_profiles=tested,
                residue_profiles=len(kept), shift=(10*area+7)//14+1, tests=tests)


def audit():
    check_catalog()
    maxima = [(r, c) for r, c in catalog() if r.bit_count() == c.bit_count() == 6]
    require({(r & s).bit_count() for (r, _), (s, _) in combinations(maxima, 2)} == {0, 1, 2, 3},
            "Unexpected pair intersection")
    require({(r, w) for r, w in histograms() if r*w >= 27}
            == {(6, 6), (4, 7), (7, 4), (3, 9), (9, 3)}, 'Incorrect large shapes')
    return [check(400, 1, 6), check(407, 2, 5), check(408, 2, 5)]


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
