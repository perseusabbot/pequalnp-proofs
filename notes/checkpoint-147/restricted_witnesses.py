"""Best fourteenth rectangle after retaining thirteen from each of two published families."""
from functools import reduce
from itertools import combinations
import json
from math import comb
from operator import or_

from catalog import catalog
from triple_pairs import HERE, ROWS, require


def footprint(box):
    r, c = box
    return sum(c << (21*i) for i in range(21) if r >> i & 1)


def check():
    rects = sorted(catalog())
    words = [footprint(b) for b in rects]
    board = sum(r << (21*i) for i, r in enumerate(ROWS))
    seeds = json.loads((HERE.parent/'checkpoint-137/witnesses.json').read_text())
    receipts = json.loads((HERE/'one-exception-witnesses.json').read_text())
    for name, boxes in seeds.items():
        found = receipts[name]
        best = 0
        for keep in combinations(boxes, 13):
            used = reduce(or_, map(footprint, keep))
            still = board & ~used
            gain = max((w & still).bit_count() for w in words)
            best = max(best, used.bit_count()+gain)
        family = list(map(tuple, found['rectangles']))
        used = reduce(or_, map(footprint, family))
        missing = [list(divmod(j, 21)) for j in range(441) if ((board ^ used) >> j) & 1]
        require(len(set(family)) == len(family) == 14 and set(family) <= set(rects) and
                len(set(family) & set(map(tuple, boxes))) >= 13, 'Invalid supplied family')
        require(sum(r.bit_count() == c.bit_count() == 6 for r,c in family) == 13, 'Wrong maximum count')
        require(missing == found['missing'] and not (used & ~board) and
                best == used.bit_count() == found['covered'] == found['best'] and
                comb(len(boxes),13) == found['tested'], 'Recorded optimum differs')
        print(name, found['tested'], 'subsets, best coverage', best)


if __name__ == '__main__':
    check()
