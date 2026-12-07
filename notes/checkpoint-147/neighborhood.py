"""Rebuild the radius-five neighborhood of the 334-zero incumbent."""
import argparse
from collections import Counter
from functools import cache
from itertools import product
import json
from math import comb
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
N = 21
MASK = (1 << N) - 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def uncovered(rows, boxes):
    missing = []
    for i, row in enumerate(rows):
        used = 0
        for a, b in boxes:
            if a >> i & 1:
                used |= b
        require(not used & ~row, 'A rectangle includes a forbidden entry')
        missing.extend(N*i+j for j in range(N) if (row ^ used) >> j & 1)
    return tuple(missing)


def maximal_extensions(rows):
    @cache
    def extend(a, b):
        # Every legal row superset can add only rows containing all of b.
        # Its column intersection ranges over exactly the intersections below.
        common = MASK
        for i, row in enumerate(rows):
            if a >> i & 1:
                common &= row
        require(a and b and (common & b) == b, 'Invalid hull')
        intersections = {common}
        for row in rows:
            if (row & b) == b:
                intersections |= {c & row for c in intersections}
        return tuple(sorted((sum(1 << i for i, row in enumerate(rows) if (row & c) == c), c)
                            for c in intersections))
    return extend


def verify_map(rows, seed, dest, perm):
    require(sorted(perm) == list(range(42)), 'Invalid label permutation')
    for i, row in enumerate(rows):
        for j in range(N):
            a, b = sorted((perm[i], perm[N+j]))
            require(a < N <= b and ((rows[a] >> (b-N)) ^ (row >> j)) & 1 == 0,
                    'The map changes the board')
    def image(box):
        a, b = box
        labels = a | (b << N)
        word = sum(1 << perm[i] for i in range(2*N) if labels >> i & 1)
        return word & MASK, word >> N
    require(frozenset(map(image,seed)) == dest, 'The map changes the family')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--notes', type=Path, default=HERE.parent)
    ap.add_argument('--check', type=Path, help='Compare the recomputed JSON with a saved result')
    args = ap.parse_args()
    board = json.loads((args.notes/'checkpoint-134/board.json').read_text())
    rows = tuple(MASK ^ r for r in board['forbidden_row_masks'])
    example = json.loads((args.notes/'checkpoint-133/plane-examples.json').read_text())['unrestricted']
    seed = tuple(map(tuple,example['rectangles']))
    require(len(seed) == len(set(seed)) == 14 and sum(r.bit_count() for r in rows)==336, 'Invalid instance')
    require(uncovered(rows,seed) == (144,283), 'Published holes differ')
    payload = '\n'.join(['21 14 5', ' '.join(map(str,rows)), *(f'{a} {b}' for a,b in seed)])+'\n'
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp)/'neighborhood'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++20',str(HERE/'neighborhood.cpp'),'-o',str(binary)], check=True)
        out = subprocess.check_output([binary],input=payload,text=True)
    lines = out.splitlines()
    label, radius, windows, states, largest = lines.pop().split()
    require(label == 'TOTAL' and int(radius)==5 and int(windows)==comb(14,5), 'Incomplete search')
    extend = maximal_extensions(rows)
    require(all(extend(a,b) == ((a,b),) for a,b in seed), 'The seed is not maximal')
    families = set()
    removed_masks = set()
    seen_hulls = set()
    raw_holes = {}
    fixed_holes = {}
    expansion_histogram = Counter()
    for line in lines:
        tag, *raw = line.split()
        mask, count, *body = map(int,raw)
        require(tag=='WITNESS' and mask.bit_count()==5 and len(body)==count+10, 'Malformed witness')
        holes = tuple(body[:count])
        fixed = frozenset(box for i,box in enumerate(seed) if not mask >> i & 1)
        hulls = tuple(zip(body[count::2],body[count+1::2]))
        require((mask,hulls) not in seen_hulls, 'Repeated hull family')
        seen_hulls.add((mask,hulls))
        removed_masks.add(mask)
        if hulls not in raw_holes:
            raw_holes[hulls] = uncovered(rows,hulls)
        # For a fixed window the hulls cover exactly the reported residual zeros.
        if mask not in fixed_holes:
            fixed_holes[mask] = set(uncovered(rows,fixed))
        fixed_misses = fixed_holes[mask]
        require(tuple(h for h in raw_holes[hulls] if h in fixed_misses)==holes and count<=2,'Incorrect holes')
        choices = [extend(a,b) for a,b in hulls]
        expansion_histogram[tuple(len(c) for c in choices)] += 1
        for completion in product(*choices):
            families.add(fixed | frozenset(completion))
    require(len(removed_masks)==int(windows),'Missing positive control in an incumbent window')
    signatures = []
    saved_maps = json.loads((HERE/'relocation-maps.json').read_text())
    for family in sorted(families,key=lambda f: sorted(f)):
        require(len(family)==14, 'A family has fewer than fourteen rectangles')
        holes = uncovered(rows,family)
        kept = [i for i,b in enumerate(seed) if b in family]
        removed = sorted(set(range(14))-set(kept))
        large = sum(a.bit_count()==b.bit_count()==6 for a,b in family)
        equivalent = large == 9
        if equivalent:
            verify_map(rows,seed,family,saved_maps[' '.join(map(str,holes))])
        else:
            require(large != sum(a.bit_count()==b.bit_count()==6 for a,b in seed),'Missing symmetry invariant')
        signatures.append(dict(removed_indices=removed, added_rectangles=sorted(family-set(seed)),
                               holes=[divmod(h,N) for h in holes], maximum_rectangles=large,
                               symmetry_equivalent_to_incumbent=equivalent))
    result = dict(radius=int(radius),total_windows=int(windows),states=int(states),largest_tree=int(largest),
                  distinct_per_window_hull_families=len(seen_hulls),
                  extension_counts={' '.join(map(str,k)):v for k,v in sorted(expansion_histogram.items())},
                  maximal_families=signatures)
    canonical = json.dumps(result,indent=2)+'\n'
    if args.check:
        require(json.loads(canonical)==json.loads(args.check.read_text()),'Saved result differs')
    print(canonical, end='')


if __name__=='__main__':
    main()
