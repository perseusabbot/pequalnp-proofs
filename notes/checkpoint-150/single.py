"""Replay the one-maximum fractional optimum, marked orbits and five integer exclusions."""
from fractions import Fraction
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'checkpoint-142'))
from frontier import Board, ROWS, bits, covered_rows, require
from frontier_dual import certificates
from frontier_filter import sparse


def orbits(board):
    """Verify transitivity on maxima, then partition cells and exceptions fixing maximum 0."""
    words = [a | b << 21 for a, b in board.maximum]
    require(set(map(int, board.image(words[0]))) == set(words), 'Maximum images differ')
    group = board.stabilizer([0], 168)
    masks = [a & ~b for a, b in zip(ROWS, covered_rows([board.maximum[0]]))]
    left = {u for u, (r, c) in enumerate(board.cells) if masks[r] >> c & 1}
    cells = []
    while left:
        u = min(left)
        r, c = board.cells[u]
        orbit = set()
        for g in group:
            x, y = sorted((g[r], g[c+21]))
            orbit.add(board.cell_ids[x, y-21])
        require(u in orbit and orbit <= left, 'Bad residual orbit')
        cells.append(sorted(orbit))
        left -= orbit
    boxes = {}
    left = set(range(len(board.other)))
    for e, (a, b) in enumerate(board.other):
        if e not in left:
            continue
        labels = list(bits(a | b << 21))
        orbit = {board.index[sum(1 << g[t] for t in labels)] for g in group}
        require(e in orbit and orbit <= left, 'Bad exceptional orbit')
        boxes[e] = sorted(orbit)
        left -= orbit
    require(len(group) == 1440 and list(map(len, cells)) == [120, 180] and
            len(boxes) == 58 and not left, 'Wrong stabilizer or incomplete orbits')
    return masks, cells, boxes


def optimum(mat, cells, boxes):
    # The integral dual assigns 8 and 5 to the two orbits, then divides by 164.
    dual = np.zeros(336, dtype=np.int64)
    dual[cells[0]] = 8
    dual[cells[1]] = 5
    require(int((mat @ dual).max()) == 164, 'Wrong maximum load')
    # Each orbit receives the indicated total fractional coefficient.
    cover = {1265: Fraction(240, 41), 2392: Fraction(225, 41)}
    hit = [Fraction(0)] * 336
    for e, value in cover.items():
        share = value / len(boxes[e])
        for j in boxes[e]:
            for u in mat.indices[mat.indptr[j]:mat.indptr[j+1]]:
                hit[u] += share
    require(all(hit[u] == 1 for u in np.flatnonzero(dual)), 'Non-unit coverage')
    cost = Fraction(int(dual.sum()), 164)
    require(cost == sum(cover.values()) == Fraction(465, 41), 'Fractional bounds disagree')
    # Round to nearest millionth solely to choose the heaviest companion.
    return str(cost), (1_000_000 * dual + 82) // 164


def mark_info(mat, w, loads, e, mass, raw):
    """First reproduce the search's starting pool. Then apply repeated direct filters."""
    active = w > 0
    active[mat.indices[mat.indptr[e]:mat.indptr[e+1]]] = False
    need = int(w[active].sum())
    area = int(active.sum())
    fresh = mat @ (active * w)
    sizes = mat @ active.astype(np.int32)
    load = int(loads[e])
    pool = (loads <= load) & (fresh + 11*load >= need)
    pool[e] = False
    initial = int(pool.sum())
    while pool.any():
        peak = int(fresh[pool].max())
        largest = int(sizes[pool].max())
        keep = pool & (fresh + 11*peak >= need) & (sizes + 11*largest >= area) & (sizes > 0)
        if np.array_equal(keep, pool):
            break
        pool = keep
    require(pool.any() and np.all((mat.T @ pool.astype(np.int32))[active] > 0),
            'Unexpected missing cell')
    v = np.array(raw, dtype=np.int64)
    require(not v[~active].any(), 'Covered cell has a replacement weight')
    demand = int(v.sum())
    cap = int((mat @ v)[pool].max())
    require(cap > 0, 'Zero capacity')
    margin = demand - 12*cap
    return dict(mark=e, multiplicity=mass, load=load, residual=area, initial_pool=initial,
                filtered_pool=int(pool.sum()), demand=demand, capacity=cap,
                margin=margin, direct_exclusion=(margin > 0))


def audit(board):
    masks, cells, boxes = orbits(board)
    mat = sparse(board)
    cost, w = optimum(mat, cells, boxes)
    weights = certificates(HERE / 'one-weights.json.gz')
    loads = mat @ w
    total = int(w.sum())
    eligible = 13*loads >= total
    marks = {}
    rows = []
    for e, orbit in boxes.items():
        require(np.all(loads[orbit] == loads[e]), 'Orbit loads differ')
        if eligible[e]:
            marks[e] = (len(orbit), int(loads[e]))
            rows.append(mark_info(mat, w, loads, e, len(orbit), weights.pop((0, e))))
    require(not weights and len(marks) == 21 and
            sum(mass for mass, _ in marks.values()) == int(eligible.sum()) == 11110,
            'Incomplete eligible set or unused weights')
    direct = [row['mark'] for row in rows if row['direct_exclusion']]
    pending = [row['mark'] for row in rows if not row['direct_exclusion']]
    require(len(direct) == 5 and len(pending) == 16, 'Direct count differs')
    report = dict(maximum=0, physical_maxima=168, stabilizer_order=1440,
                  residual_orbit_sizes=list(map(len, cells)), exceptional_orbits=len(boxes),
                  fractional_minimum=cost, weight=total, capacity=int(loads.max()),
                  eligible_rectangles=int(eligible.sum()), marked_orbits=len(marks),
                  direct_exclusions=direct, passed_to_search=pending, marks=rows)
    return report, masks, w.tolist(), marks


def prepare(board):
    """Return masks, rank weights and mark ID -> (orbit size, original load) for the search."""
    report, masks, w, marks = audit(board)
    require(report == json.loads((HERE / 'single.json').read_bytes()), 'Inventory differs')
    return masks, w, marks


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        print(json.dumps(audit(Board(Path(tmp)))[0], indent=2))
