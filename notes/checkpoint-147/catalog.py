"""Close every seed from PortableGeometry.candidate and count the resulting boxes."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import re

ROWS = (1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680,
        41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778,
        102405, 204810, 409620, 819240, 1638480)
N = len(ROWS)
ALL = (1 << N) - 1
COLS = tuple(sum(((row >> j) & 1) << i for i, row in enumerate(ROWS))
             for j in range(N))

def allowed(mask, blocking):
    return sum(1 << j for j, line in enumerate(blocking) if not mask & line)

def catalog():
    maximal = set()
    for transpose, limit in [(False, 6), (True, 5)]:
        blockers, dual = (ROWS, COLS) if transpose else (COLS, ROWS)
        for size in range(limit + 1):
            for seed in combinations(range(N), size):
                mask = sum(1 << i for i in seed)
                other = allowed(mask, blockers)
                full = allowed(other, dual)
                if full and other:
                    maximal.add((other, full) if transpose else (full, other))
    return maximal

def rotate(mask, k):
    return (mask << k & ALL) | (mask >> (N - k))

def representative(a, b):
    return min((rotate(a, k), rotate(b, k)) for k in range(N))

def compare_reference(path, maximal):
    text = path.read_text()
    cols_block = text.split('def colMasks : Array (Array (Nat)) := #[', 1)[1].split('\n\n', 1)[0]
    cols = [int(n) for n in re.findall(r'\d+', cols_block)]
    row_parts = re.findall(r'def rowMasksPart(\d+) : Array \(Nat\) := #\[([^\]]*)\]', text)
    rows = [int(n) for _, values in sorted(row_parts, key=lambda p: int(p[0]))
            for n in re.findall(r'\d+', values)]
    assert len(rows) == len(cols) == 1205
    deck = {(rotate(a, k), rotate(b, k)) for a, b in zip(rows, cols) for k in range(N)}
    assert deck == maximal | {(0, ALL), (ALL, 0)}
    print('reference 1,205 orbit representatives expand to the identical catalog, including empty sides')

if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('reference', nargs='?', type=Path,
                        help='optional path to upstream L_meta_9338.lean')
    args = parser.parse_args()
    maximal = catalog()
    for a, b in maximal:
        assert a == allowed(b, ROWS) and b == allowed(a, COLS)
    shapes = Counter((a.bit_count(), b.bit_count()) for a, b in maximal)
    sizes = Counter(a.bit_count() * b.bit_count() for a, b in maximal)
    assert sizes[36] == 168 and len(maximal) == 25235
    print('seed count', sum(comb(N,k) for limit in [6,5] for k in range(limit+1)))
    print('nonempty maximal', len(maximal), 'maximum area', max(sizes),
          'maximum boxes', sizes[36], 'other boxes', len(maximal) - sizes[36])
    print('shapes', sorted(shapes.items()))
    orbit_sizes = Counter(representative(a, b) for a, b in maximal)
    assert Counter(orbit_sizes.values()) == {21: 1201, 7: 2}
    assert sum(a.bit_count() * b.bit_count() == 36 for a,b in orbit_sizes) == 8
    print('nonempty shift orbits', len(orbit_sizes), 'maximum-area orbits', 8)
    if args.reference:
        compare_reference(args.reference, maximal)
