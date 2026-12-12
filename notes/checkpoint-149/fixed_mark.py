"""Certify the exact fractional cost at pair (0,2), marked exception 10892."""
from fractions import Fraction
from pathlib import Path
import json
from tempfile import TemporaryDirectory

import numpy as np

from solver import Board, HERE, PRIOR, ROWS, certificates, require, sparse
from frontier import bits, covered_rows
from rectangles import perm_mask
from pair_trees import inventory

KEY = (1, 10892)


def check(board, roots):
    i, e = KEY
    masks, initial = roots[i]
    mat = sparse(board)
    pair = [0, 2]
    fixed = [board.maximum[j] for j in pair]
    require([x & ~y for x, y in zip(ROWS, covered_rows(fixed))] == masks, 'Wrong pair')
    active = np.array([bool(mask >> c & 1) for r, mask in enumerate(masks)
                       for c in bits(ROWS[r])])
    active[mat.indices[mat.indptr[e]:mat.indptr[e+1]]] = False
    w = np.array(initial, dtype=np.int64)
    loads = mat @ w
    allowed = (loads <= loads[e]) & (mat @ (w*active) >= int(w.sum())-11*loads[e])
    allowed[e] = False
    require(int(active.sum()) == 246 and int(allowed.sum()) == 24724, 'Different residual')
    post = json.loads((HERE/'exceptional-weight.json').read_bytes())
    require(len(post) == 336 and all(type(x) is int and 0 <= x <= 10**6 for x in post)
            and not np.any(np.array(post)[~active]), 'Illegal replacement')
    peak = int((mat @ np.array(post, dtype=np.int64))[allowed].max())
    dual = Fraction(sum(post), peak)

    # Each total fractional coefficient is spread equally across the images
    # of the listed rectangle under the group fixing the pair and mark.
    def code(box):
        return box[0] | (box[1] << 21)
    label = code(board.other[e])
    moves = [perm_mask(g) for g in board.stabilizer(pair, 3360)
             if sum(1 << g[t] for t in bits(label)) == label]
    require(len(moves) == 36, 'Unexpected stabilizer')
    hit = [Fraction(0)]*336
    primal = Fraction(0)
    support = set()
    for key, raw in json.loads((HERE/'fractional-cover.json').read_bytes()).items():
        j = int(key)
        cost = Fraction(raw)
        require(cost > 0 and 0 <= j < 25067, 'Invalid term')
        orbit = {board.index[move(code(board.other[j]))] for move in moves}
        require(j in orbit and support.isdisjoint(orbit), 'Overlapping terms')
        support.update(orbit)
        for t in orbit:
            require(allowed[t], 'Forbidden member')
            for u in mat.indices[mat.indptr[t]:mat.indptr[t+1]]:
                hit[u] += cost / len(orbit)
        primal += cost
    require(all(hit[u] == 1 for u in np.flatnonzero(active)), 'Non-unit fractional coverage')
    require(primal == dual == Fraction(4967, 477), 'Bounds do not coincide')
    return dict(pair=pair, mark=e, residual=int(active.sum()), pool=int(allowed.sum()),
                group=len(moves), support=len(support), demand=sum(post), cap=peak,
                optimum=str(dual)), post


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        b = Board(Path(tmp))
        weights = certificates(PRIOR/'pair-tree-weights.json.gz')
        _, roots, _ = inventory(b, weights, {})
        print(json.dumps(check(b, roots)[0], indent=2))
