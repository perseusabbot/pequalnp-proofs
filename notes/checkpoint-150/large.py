"""Check the necessity of area 28 among fourteen maximal exceptions."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'checkpoint-147'))
from catalog import catalog


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def slack(small):
    return sum(r*((w+2)//3)-9 for r, w in small)


@cache
def axis(m, n, small, other_duplicate):
    """Minimize the row score for each permitted number of repeated labels."""
    budget = slack(small)
    widths = sorted(Counter(w for r, w in small).items())
    totals = tuple(sum(r for r, w in small if w == width) for width, _ in widths)
    limits = tuple(count for _, count in widths)
    types = []
    for u in product(*(range(count+1) for count in limits)):
        actual = sum(q*w for q, (w, _) in zip(u, widths))
        rounded = sum(q*((w+2)//3) for q, (w, _) in zip(u, widths))
        for f in range(3):
            for h in range(min(5, n)+1):
                excess = 9*f + 3*h + actual - 16
                a = 3*f + h + rounded - 6
                if excess < (4 if f == 2 else 0) or not 0 <= a <= budget:
                    continue
                loss = max(excess - 3*f*h, -int(f == 2)*other_duplicate)
                types.append((f, a, u, 2*f*h+loss))

    @cache
    def best(left, remaining, coins, counts, duplicate):
        if not left:
            return 0 if remaining == coins == duplicate == 0 and not any(counts) else None
        if remaining > left + duplicate or remaining < 2*duplicate:
            return None
        if any(c > left*limit for c, limit in zip(counts, limits)):
            return None
        result = None
        for f, a, u, score in types:
            if f > remaining or a > coins or (f == 2 and not duplicate):
                continue
            rest = tuple(c-q for c, q in zip(counts, u))
            if any(c < 0 for c in rest):
                continue
            price = best(left-1, remaining-f, coins-a, rest, duplicate-(f == 2))
            if price is not None and (result is None or price+score < result):
                result = price+score
        return result

    result = [best(21, 3*m, budget, totals, z) for z in range(1+min(1, budget))]
    best.cache_clear()
    return result


def check():
    shapes = {(r.bit_count(), c.bit_count()) for r, c in catalog()}
    use = {s for s in shapes if 21 <= s[0]*s[1] <= 27}
    require(use == {(3, 9), (9, 3), (5, 5), (4, 6), (6, 4), (3, 8),
                    (8, 3), (2, 12), (12, 2)}, 'Unexpected shapes')
    ordinary = sorted(s for s in use if s[0]*s[1] < 27)
    by_count = []
    for k in range(4):
        shapes_seen = 0
        margins = []
        for small in combinations_with_replacement(ordinary, k):
            transposed = tuple(sorted((w, r) for r, w in small))
            excess = 42 - sum(27-r*w for r, w in small)
            if excess < 36 or min(slack(small), slack(transposed)) < 0:
                continue
            require(excess <= 38 or max(slack(small), slack(transposed)) <= 1,
                    'Need to check higher duplications')
            require(k < 3 or set(small) == {(5, 5)}, 'Unexpected triple')
            shapes_seen += 1
            for m in range((15-k)//2, 8):
                n = 14-k-m
                for d in range(1+min(int(k < 3), slack(small))):
                    for e in range(1+min(int(k < 3), slack(transposed))):
                        row = axis(m, n, small, e)[d]
                        col = axis(n, m, transposed, d)[e]
                        if row is None or col is None:
                            continue
                        gap = row + col - 2*m*n - 2*excess
                        require(gap > 0, f'Joint profile remains at {small}, {m}, {d}, {e}')
                        margins.append(gap)
        by_count.append(dict(smaller_members=k, viable_oriented_multisets=shapes_seen,
                             paired_scores=len(margins), minimum_gap=min(margins, default=None)))
    return by_count


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
