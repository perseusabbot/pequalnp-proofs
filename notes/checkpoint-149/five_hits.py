"""Check that no zero in a 14-cover is covered six or more times."""
from itertools import combinations
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'checkpoint-142'))
from frontier import Board, bits, covered_rows, require
from frontier_filter import sparse


def vector(raw, covered, through_need):
    # The center (0,1) has index zero. Its weight pays once per required hit.
    require(len(raw) == 336 and all(type(x) is int and 0 <= x <= 10**6 for x in raw),
            'Malformed weights')
    w = np.array(raw, dtype=np.int64)
    require(not w[covered].any(), 'Covered cell other than center has positive weight')
    return w, int(w.sum()) + (through_need - 1)*int(w[0])


def word(box):
    return box[0] | (box[1] << 21)


def audit(board, packet):
    require(board.cells[0] == (0, 1), 'Unexpected center')
    require({tuple(sorted((g[0], g[22]))) for g in board.group} ==
            {(r, c+21) for r, c in board.cells}, 'Incomplete center orbit')
    group = [g for g in board.group if {g[0], g[22]} == {0, 22}]
    require(len(group) == 720, 'Wrong stabilizer order')
    names = {word(box): i for i, box in enumerate(board.maximum)}
    labels = [list(bits(word(box))) for box in board.maximum]
    moves = [[names[sum(1 << g[j] for j in box)] for box in labels] for g in group]
    require(all(sorted(m) == list(range(168)) for m in moves), 'Not a permutation')
    todo = set().union(*(set(combinations(range(168), m)) for m in range(3)))
    count = len(todo)
    mat = sparse(board)
    through = mat[:, [0]].toarray().ravel().astype(bool)

    branches = {}
    for i, e, mass, raw in packet['branches']:
        require(all(type(x) is int for x in [i, e, mass]) and (i, e) not in branches,
                'Malformed marked case')
        branches[i, e] = (mass, raw)

    summary = []
    for i, (ids, mass, raw) in enumerate(packet['roots']):
        require(all(type(x) is int for x in [*ids, mass]) and todo and
                tuple(ids) == min(todo, key=lambda k: (len(k), k)),
                'Wrong maximum representative')
        images = [tuple(sorted(move[j] for j in ids)) for move in moves]
        orbit = set(images)
        require(orbit <= todo and tuple(ids) in orbit and len(orbit) == mass, 'Wrong maximum orbit')
        todo -= orbit
        sym = [g for g, image in zip(group, images) if image == tuple(ids)]
        require(len(sym)*mass == 720, 'Wrong branch stabilizer order')
        fixed = [board.maximum[j] for j in ids]
        hit = sum((a & 1) * ((b >> 1) & 1) for a, b in fixed)
        used = covered_rows(fixed)
        covered = np.array([bool(used[r] >> c & 1) for r, c in board.cells])
        covered[0] = False
        w, demand = vector(raw, covered, 6-hit)
        loads = mat @ w
        slots = 14 - len(ids)
        cap = int(loads.max())
        margin = demand - slots*cap
        row = dict(maximum=ids, multiplicity=mass, maxima_through_center=hit,
                   demand=demand, capacity=cap, margin=margin)
        if margin > 0:
            summary.append(row)
            continue

        # No seventh hit is possible, even for the five unresolved roots.
        require(margin + int(w[0]) > 0 and hit == len(ids), 'Unexpected open root')
        quota = 6 - hit
        through_cap = int(loads[through].max())
        eligible = (~through) & (8*loads + quota*through_cap >= demand)
        left = set(map(int, np.flatnonzero(eligible)))
        decisions = []
        while left:
            e = min(left)
            labels = list(bits(word(board.other[e])))
            images = {board.index[sum(1 << g[j] for j in labels)] for g in sym}
            require(e in images and images <= left and all(loads[j] == loads[e] for j in images),
                    'Invalid heaviest-mark orbit')
            left -= images
            size, raw = branches.pop((i, e))
            require(size == len(images), 'Wrong marked multiplicity')

            # Check that the supplied weights preserve all original load
            # comparisons after reducing to the representative mark.
            # The full cell invariance check below handles even ties.
            mask = covered.copy()
            mask[mat.indices[mat.indptr[e]:mat.indptr[e+1]]] = True
            v, needed = vector(raw, mask, quota)
            pool = through | (loads <= loads[e])
            pool[e] = False
            fresh = mat @ v
            cost = quota*int(fresh[through].max()) + 7*int(fresh[pool & ~through].max())
            require(needed > cost, 'A secondary weight failed')
            decisions.append(dict(mark=e, multiplicity=size, demand=needed, capacity=cost,
                                  margin=needed-cost))
        for g in sym:
            for u, (r, c) in enumerate(board.cells):
                a, b = sorted((g[r], g[c+21]))
                require(w[u] == w[board.cell_ids[a, b-21]], 'Asymmetric root weight')
        require(decisions and sum(x['multiplicity'] for x in decisions) == int(eligible.sum()),
                'Incomplete mark list')
        row.update(through_cap=through_cap, seventh_hit_margin=margin+int(w[0]),
                   eligible=int(eligible.sum()), marks=decisions)
        summary.append(row)
    require(not todo and not branches, 'Missing maximum orbit or unused marked case')
    leaves = [m for row in summary for m in row.get('marks', [])]
    return dict(center=[0, 1], stabilizer=len(group), maximum_choices=count,
                classes=len(summary), direct=sum(row['margin'] > 0 for row in summary),
                marked_cases=len(leaves), minimum_marked_margin=min(m['margin'] for m in leaves),
                upper_bound=5, roots=summary)


if __name__ == '__main__':
    data = (HERE/'five-hit-weights.json.gz').read_bytes()
    with TemporaryDirectory() as tmp:
        result = audit(Board(Path(tmp)), json.loads(gzip.decompress(data)))
    result['weight_sha256'] = sha256(data).hexdigest()
    print(json.dumps(result, indent=2))
