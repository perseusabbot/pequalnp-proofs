"""Necessary shapes for six rectangles missing an eight-member row or column."""
from collections import Counter
from itertools import permutations
import json

from axis import require


def families(prefix, choices):
    if len(prefix) == 5:
        yield prefix
        return
    for j, x in enumerate(choices):
        # Increasing numerical order already excludes a later subset of x.
        yield from families(prefix+(x,), [y for y in choices[j+1:] if x & y != x])


def audit():
    # At area 252, exactly three memberships per residual column would cap
    # the excess-pair count at six and violate the trace estimate.
    gap = 10*252**2 - (5184*(3*252-480+2*6)-304*(20*144+25*12))
    require(gap > 0 and 6*4+4*6 == 48, 'Ten projections remain possible')
    fewer, empty = 0, 0
    retained = Counter()
    for sets in families((), list(range(1, 63))):
        sizes = [sum(x >> k & 1 for x in sets) for k in range(6)]
        if 0 in sizes or 5 in sizes:
            empty += 1
            continue
        differences = {x & ~y for x, y in permutations(sets, 2)}
        forced = tuple(sorted(n for k, n in enumerate(sizes) if (1 << k) in differences))
        if len(forced) >= 4:
            fewer += 1
            continue
        require(2 <= len(forced) <= 3 and set(forced) <= {2, 3}, 'Unexpected forced positions')
        retained[forced] += 1
    return dict(trace_gap=gap, impossible_sizes=empty, fewer_than_three_free=fewer,
                remaining=[dict(forced_column_counts=k, antichains=v)
                           for k, v in sorted(retained.items())])


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
