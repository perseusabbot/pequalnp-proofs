"""Check the covering triples realized by the fourteen- and fifteen-rectangle witnesses."""
from itertools import combinations
import json

from triple_pairs import HERE, ROWS, SEED, covered_rows, local_triples, require, six_rectangles


def triples_in(family, boxes, row, col):
    chosen = {i for i, box in enumerate(boxes) if box in family}
    result = []
    for i, triples in enumerate(row):
        for t in sorted(triples):
            if set(t) <= chosen:
                j, = [j for j, group in enumerate(col) if t in group]
                result.append(dict(row=i, column=j, labels=list(t),
                                   indices=[family.index(boxes[h]) for h in t]))
    return result


def report():
    boxes = six_rectangles()
    row, col = (local_triples(boxes, axis) for axis in [0, 1])
    seed = list(map(tuple, SEED))
    seven = seed.copy()
    seven[2], seven[11] = (131121, 835908), (1095200, 141)
    eight = list(map(tuple, json.loads((HERE/'eight-maximum-seed.json').read_text())['rectangles']))
    data = []
    for count, family in [(7, seven), (8, eight), (9, seed)]:
        used = covered_rows(family)
        missing = [[r, c] for r in range(21) for c in range(21) if (ROWS[r] & ~used[r]) >> c & 1]
        results = triples_in(family, boxes, row, col)
        require(len(family) == len(set(family)) == 14 and len(missing) == 2 and
                sum(b in boxes for b in family) == count, 'Wrong near-cover')
        require(len(results) == count-3 and
                any(set(a['labels']).isdisjoint(b['labels']) for a, b in combinations(results, 2)),
                'Disjoint covering triples missing')
        data.append(dict(maximum_rectangles=count, covering_triples=results, holes=missing))

    posted = json.loads((HERE.parent/'checkpoint-134/board.json').read_text())['published_fifteen']
    published = json.loads((HERE/'sharp-15.json').read_text())
    require(posted == published['rectangles'], 'Published rectangle data differs')
    family = list(map(tuple, posted))
    rows = triples_in(family, boxes, row, col)
    require(covered_rows(family) == list(ROWS) and len(family) == 15 and len(rows) == 6 and
            rows == published['witness_triples'], 'Upstream fifteen-cover triples differ')
    return dict(near_covers=data, complete_cover=dict(rectangles=15, covering_triples=rows))


if __name__ == '__main__':
    print(json.dumps(report(), indent=2))
