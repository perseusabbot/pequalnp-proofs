"""Check fractional optima and the first integer exclusions with exactly two maxima."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent


def geometry(board, pair, seen):
    """Partition the uncovered cells and exceptional rectangles under the pair stabilizer."""
    fixed = [board.maximum[h] for h in pair]
    words = np.array([a | (b << 21) for a, b in board.maximum], dtype=np.uint64)
    order = np.argsort(words)
    images = []
    for i in pair:
        moved = board.image(int(words[i]))
        ranks = np.searchsorted(words[order], moved)
        require(np.all(ranks < 168) and np.array_equal(words[order[ranks]], moved),
                'Missing maximum image')
        images.append(order[ranks])
    a, b = np.sort(np.stack(images), axis=0)
    require(np.all(a < b), 'Coincident images')
    codes = np.unique(a + b * (b - 1) // 2)
    require(not seen[codes].any(), 'Overlapping pair classes')
    seen[codes] = True
    sym = board.stabilizer(pair, len(codes))
    rows, cols = [(x & y).bit_count() for x, y in zip(*fixed)]
    require(rows == cols, 'Unexpected overlap')
    masks = covered_rows(fixed)
    left = {u for u, (r, c) in enumerate(board.cells) if not (masks[r] >> c & 1)}
    require(len(left) == 264 + rows*cols, 'Wrong residual area')
    cells = []
    while left:
        u = min(left)
        r, c = board.cells[u]
        orbit = set()
        for g in sym:
            x, y = sorted((g[r], g[21+c]))
            orbit.add(board.cell_ids[x, y-21])
        require(u in orbit and orbit <= left, 'Invalid cell orbit')
        cells.append(sorted(orbit))
        left -= orbit
    available = set(range(len(board.other)))
    boxes = {}
    for e, (a, b) in enumerate(board.other):
        if e not in available:
            continue
        labels = list(bits(a | (b << 21)))
        orbit = {board.index[sum(1 << g[u] for u in labels)] for g in sym}
        require(e in orbit and orbit <= available, 'Invalid exceptional orbit')
        boxes[e] = sorted(orbit)
        available -= orbit
    require(not available, 'Missing exceptional rectangle')
    return len(codes), len(sym), rows*cols, cells, boxes


def optimum(data, cells, boxes, mat):
    """A feasible packing and matching fractional cover fix the exact optimum."""
    weights = data['weights']
    cap, denominator = data['capacity'], data['denominator']
    require(len(weights) == len(cells) and all(type(v) is int and 0 <= v <= 10**7 for v in weights)
            and all(type(v) is int and 0 < v <= 10**7 for v in [cap, denominator]), 'Bad integers')
    residual = np.zeros(336, dtype=bool)
    dual = np.zeros(336, dtype=np.int64)
    for orbit, v in zip(cells, weights):
        residual[orbit] = True
        dual[orbit] = v
    require((mat @ dual).max() == cap, 'Dual capacity violated')
    # An entry [e,n] gives a total n/denominator shared uniformly by this orbit.
    # Check the actual cell contributions, without relying on their uniformity.
    hit = [Fraction(0)] * 336
    used = set()
    cost = Fraction(0)
    for e, n in data['cover']:
        require(type(e) is int and e in boxes and e not in used
                and type(n) is int and n > 0, 'Bad fractional support')
        used.add(e)
        cost += Fraction(n, denominator)
        share = Fraction(n, denominator * len(boxes[e]))
        for j in boxes[e]:
            for u in mat.indices[mat.indptr[j]:mat.indptr[j+1]]:
                hit[u] += share
    require(all(hit[u] >= 1 for u in np.flatnonzero(residual)), 'Insufficient fractional coverage')
    require(cost == Fraction(int(dual.sum()), cap) < 12, 'Primal and dual costs differ or exceed budget')
    # Rounding is used only to rank a heaviest companion, independently of the exact optimum.
    rank = (2_000_000 * dual + cap) // (2 * cap)
    return str(cost), residual, rank


def check_mark(mat, residual, w, loads, e, raw):
    active = residual.copy()
    active[mat.indices[mat.indptr[e]:mat.indptr[e+1]]] = False
    v = active * w
    demand = int(v.sum())
    area = int(active.sum())
    load = mat @ v
    sizes = mat @ active.astype(np.int32)
    pool = loads <= loads[e]
    pool[e] = False
    while pool.any():
        cap = int(load[pool].max())
        height = int(sizes[pool].max())
        keep = pool & (load + 10*cap >= demand) & (sizes + 10*height >= area) & (sizes > 0)
        if np.array_equal(keep, pool):
            break
        pool = keep
    missing = np.flatnonzero(active & ((mat.T @ pool.astype(np.int32)) == 0))
    record = dict(pool=int(pool.sum()))
    if len(missing):
        require(raw is None, 'Unexpected extra certificate')
        return dict(record, missing_cell=int(missing[0]))
    if raw is None:
        return dict(record, open=True)
    weight = np.array(raw, dtype=np.int64)
    require(not weight[~active].any(), 'Certificate assigns weight to a covered cell')
    margin = int(weight.sum()) - 11 * int((mat @ weight)[pool].max())
    require(margin > 0, 'Certificate fails to exclude eleven more companions')
    return dict(record, margin=margin)


def verify(board, root_weights=None):
    data = json.loads((HERE / 'two-maximum-fractions.json').read_bytes())
    duals = certificates(HERE / 'two-maximum-duals.json.gz')
    seen = np.zeros(14028, dtype=bool)
    mat = sparse(board)
    roots = []
    for i, row in enumerate(data):
        pair = row['maximum']
        require(len(pair) == 2 and all(type(h) is int for h in pair)
                and 0 <= pair[0] < pair[1] < 168, 'Bad maximum pair')
        mass, order, overlap, cells, boxes = geometry(board, pair, seen)
        cost, active, w = optimum(row, cells, boxes, mat)
        if root_weights is not None:
            root_weights.append(w.tolist())
        loads = mat @ w
        total = int(w.sum())
        eligible = 12*loads >= total
        marks = []
        for e, orbit in boxes.items():
            require(np.all(loads[orbit] == loads[e]), 'Weight is not invariant')
            if eligible[e]:
                checked = check_mark(mat, active, w, loads, e, duals.pop((i, e), None))
                marks.append(dict(mark=e, multiplicity=len(orbit), load=int(loads[e]), **checked))
        require(sum(m['multiplicity'] for m in marks) == int(eligible.sum()), 'Missing eligible rectangle')
        roots.append(dict(maximum=pair, common_cells=overlap, physical_pairs=mass, stabilizer_order=order,
                          residual_cells=int(active.sum()), cell_orbits=len(cells), exceptional_orbits=len(boxes),
                          fractional_minimum=cost, weight=total, capacity=int(loads.max()),
                          eligible_rectangles=int(eligible.sum()), marked_orbits=len(marks),
                          no_companion=sum('missing_cell' in m for m in marks),
                          integer_exclusions=sum('margin' in m for m in marks),
                          remaining=sum('open' in m for m in marks), marks=marks))
    require(seen.all() and len(roots) == 4 and not duals, 'Incomplete census or unused certificate')
    totals = {key:sum(root[key] for root in roots)
              for key in ('physical_pairs', 'marked_orbits', 'no_companion', 'integer_exclusions', 'remaining')}
    require(totals['marked_orbits'] == sum(totals[k] for k in ('no_companion', 'integer_exclusions', 'remaining')),
            'Inconsistent totals')
    return dict(**totals, roots=roots)


def configure(notes):
    global Board, bits, covered_rows, require, certificates, sparse
    sys.path.insert(0, str(notes / 'checkpoint-142'))
    from frontier import Board, bits, covered_rows, require
    from frontier_dual import certificates
    from frontier_filter import sparse


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--notes', type=Path, default=HERE.parent)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    configure(args.notes)

    with TemporaryDirectory() as tmp:
        result = verify(Board(Path(tmp)))
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    else:
        require(result == json.loads((HERE / 'two-maximum.json').read_bytes()), 'Result differs')
    print(result['physical_pairs'], 'maximum pairs in four classes with exact fractional optima,',
          result['marked_orbits'], 'marked cases,', result['remaining'], 'open')
