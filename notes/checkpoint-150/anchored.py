"""Check which heaviest companions of exception 14 fail direct integer tests."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from anchor import Board, HERE, require, verify
from single import certificates


def check(board):
    report, mat, w, loads, boxes = verify(board, details=True)
    require(report == json.loads((HERE/'anchor.json').read_bytes()), 'Anchor inventory differs')
    anchor = report['anchor']
    data = certificates(HERE/'anchor-prune.json.gz')
    missing, cuts, pending = [], [], []
    for e in report['representatives']:
        active = w > 0
        active[mat.indices[mat.indptr[e]:mat.indptr[e+1]]] = False
        demand = int(w[active].sum())
        area = int(active.sum())
        fresh = mat @ (w*active)
        sizes = mat @ active.astype(np.int32)
        pool = (loads <= loads[e]) & (fresh + 11*loads[e] >= demand)
        pool[[anchor, e]] = False
        while pool.any():
            keep = (pool & (fresh + 11*fresh[pool].max() >= demand) &
                    (sizes + 11*sizes[pool].max() >= area) & (sizes > 0))
            if np.array_equal(keep, pool):
                break
            pool = keep
        holes = np.flatnonzero(active & (mat.T @ pool.astype(np.int32) == 0))
        if len(holes):
            missing.append(dict(mark=e, uncovered=int(holes[0])))
        elif (anchor, e) in data:
            v = np.array(data.pop((anchor, e)), dtype=np.int64)
            require(not v[~active].any(), 'Replacement weight on covered cell')
            cap = int((mat @ v)[pool].max())
            total = int(v.sum())
            require(total > 12*cap, 'Insufficient margin')
            cuts.append(dict(mark=e, pool=int(pool.sum()), demand=total, capacity=cap,
                             margin=total-12*cap))
        else:
            pending.append(e)
    require(not data, 'Unused weights')
    return dict(anchor=anchor, eligible=report['marked_orbits'],
                missing_cell_count=len(missing), weight_count=len(cuts),
                open_count=len(pending), open_physical=sum(len(boxes[e]) for e in pending),
                missing=missing, open=pending, exclusions=cuts)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        print(json.dumps(check(Board(Path(tmp))), indent=2))
