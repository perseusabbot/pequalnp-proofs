"""Bound matchings of fivefold cells in a 14-cover by exact integer weights."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'checkpoint-148'))
from multiplicity import Board, catalog, bits, require, ROWS


def matchings(board, n):
    # Two cells are adjacent when their rows and columns differ and both
    # crosses are zeros. A clique gives a matching in an all-zero rectangle.
    adjacent = [{i for i, (r, c) in enumerate(board.cells)
                 if x != r and y != c and ROWS[x] >> c & 1 and ROWS[r] >> y & 1}
                for x, y in board.cells]

    def extend(prefix, left):
        if len(prefix) == n:
            yield prefix
            return
        for i in left:
            yield from extend(prefix+(i,), {j for j in left & adjacent[i] if j > i})

    return set(extend((0,), adjacent[0]))


def audit(board, packet):
    require(board.cells[0] == (0, 1), 'Wrong first cell')
    # Group all symmetries by the cell that they send to (0,1).
    to_first = {}
    for g in board.group:
        r, c = sorted((g.index(0), g.index(22)))
        to_first.setdefault(board.cell_ids[r, c-21], []).append(g)
    require(set(to_first) == set(range(336)), 'Missing representative transport')
    labels = [tuple(bits(a | (b << 21))) for a, b in board.maximum]
    index = {a | (b << 21): i for i, (a, b) in enumerate(board.maximum)}
    mat = catalog(board)
    big = np.arange(25235) >= 25067

    def data(weights, demand):
        require(len(weights) == 336 and all(type(w) is int and 0 <= w <= 10**7 for w in weights),
                'Bad weight vector')
        w = np.array(weights, dtype=np.int64)
        return mat @ w, int(demand @ w)

    def triple(case, stabilizer, demand, marked):
        # First exclude an insufficient number of common members, allowing
        # two maxima. A zero limit simply forbids common members outright.
        limit, price, bonus, raw = case['common']
        require(type(limit) is int and limit in (0, 1) and
                all(type(x) is int and 0 <= x <= 10**7 for x in (price, bonus)),
                'Invalid common-member bound')
        common = (mat @ marked == 3)
        loads, total = data(raw, demand)
        priced = loads - price*big - bonus*common
        cap = int((priced if limit else priced[~common]).max())
        gap = total - 14*cap - 2*price - limit*bonus
        require(gap > 0, 'Insufficient common-member margin')

        # Then allow arbitrary common members, but only zero or one maximum.
        # Intersect the lists of possible single maxima for all root weights.
        candidates = set(range(168))
        no_max = False
        for raw in case['first']:
            loads, total = data(raw, demand)
            cap = int(loads[~big].max())
            no_max |= total > 14*cap
            candidates &= set(map(int, np.flatnonzero(loads[big] + 13*cap >= total)))
        require(no_max, 'The all-exception case survived')
        count = len(candidates)
        margins = []
        for j, raw in case['fixed']:
            require(type(j) is int and j in candidates, 'Invalid designated maximum')
            loads, total = data(raw, demand)
            margin = total - int(loads[25067+j]) - 13*int(loads[~big].max())
            require(margin > 0, 'Maximum-specific bound failed')
            margins.append(margin)
            orbit = {index[sum(1 << g[u] for u in labels[j])] for g in stabilizer}
            require(j in orbit, 'Representative absent')
            candidates -= orbit
        require(not candidates, 'A single maximum survived')
        return dict(required_common=limit+1, common_margin=gap, candidate_maxima=count,
                    fixed_margins=margins)

    result = []
    available = list(reversed(packet))
    for n in (3, 4):
        todo = matchings(board, n)
        count = len(todo)
        require((336*count) % n == 0, 'Nonintegral matching count')
        roots = []
        while todo:
            case = available.pop()
            ids = tuple(case['ids'])
            require(all(type(i) is int for i in ids) and ids == min(todo), 'Wrong matching')
            orbit, stabilizer = set(), []
            for i in ids:
                for g in to_first[i]:
                    image = []
                    for j in ids:
                        r, c = board.cells[j]
                        x, y = sorted((g[r], g[c+21]))
                        image.append(board.cell_ids[x, y-21])
                    key = tuple(sorted(image))
                    orbit.add(key)
                    if key == ids:
                        stabilizer.append(g)
            require(ids in orbit and orbit <= todo and len(orbit)*len(stabilizer) == n*720,
                    'Matching orbit differs')
            todo -= orbit
            marked = np.zeros(336, dtype=np.int64)
            marked[list(ids)] = 1
            demand = 1 + 4*marked
            row = dict(cell_ids=ids, anchored_orbit=len(orbit), stabilizer=len(stabilizer))
            if n == 4:
                loads, total = data(case['weights'], demand)
                cap = int(loads[~big].max())
                margin = total - 12*cap - 2*max(cap, int(loads[big].max()))
                require(margin > 0, 'Four-cell bound failed')
                row['margin'] = margin
            else:
                row.update(triple(case, stabilizer, demand, marked))
            roots.append(row)
        result.append(dict(size=n, containing_first=count, physical_matchings=336*count//n,
                           classes=len(roots), roots=roots))
    require(not available, 'Extra matching data')
    return result


if __name__ == '__main__':
    data = (HERE/'matching-weights.json.gz').read_bytes()
    with TemporaryDirectory() as tmp:
        result = audit(Board(Path(tmp)), json.loads(gzip.decompress(data)))
    print(json.dumps(dict(weight_sha256=sha256(data).hexdigest(), matching_checks=result), indent=2))
