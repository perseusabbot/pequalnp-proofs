"""Check short integer certificates for three fixed maximum rectangles at size thirteen."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'checkpoint-140'))
from weights import Checker, require


def check(checker, packet):
    cases = json.loads(packet)
    mass = checker.complete_maximum_orbits(cases, 3)
    require(len(cases) == 20, 'Unexpected number of marked triples')
    decisions = []

    def loads(raw, holes):
        require(len(raw) == 336 and all(type(x) is int and 0 <= x <= 1_000_000 for x in raw),
                'Invalid weights')
        w = np.array(raw, dtype=np.int64)
        require(not w[~holes].any(), 'A covered cell has weight')
        return int(w.sum()), checker.loads(w)

    for j, case in enumerate(cases):
        holes = np.ones(336, dtype=bool)
        for i in case['maximum']:
            holes[checker.box_cells(checker.maximum[i])] = False
        total, load = loads(case['w'], holes)
        cap = int(load.max())
        children = case.get('children', [])
        if total <= 10*cap:
            pivot = checker.coords[tuple(case['pivot'])]
            require(holes[pivot], 'Pivot already covered')
            touches = np.any(checker.postings == pivot, axis=1)
            possible = {checker.other[i] for i in np.flatnonzero(touches & (load + 9*cap >= total))}
            require(possible, 'Published branch has no eligible pivot rectangle')
            for raw_box, w in children:
                box = tuple(raw_box)
                require(box in possible, 'Repeated or ineligible child')
                possible.remove(box)
                remaining = holes.copy()
                remaining[checker.box_cells(box)] = False
                needed, supply = loads(w, remaining)
                require(needed > 9*int(supply.max()), 'Nine rectangles pass a terminal certificate')
            require(not possible, 'Some possible pivot rectangles were omitted')
        else:
            require(not children and 'pivot' not in case, 'Unexpected branches at a terminal root')
        decisions.append(dict(orbit=j, fixed=case['maximum'], total=total, cap=cap, children=len(children)))
    n = sum(r['children'] for r in decisions)
    return dict(triple_orbits=len(cases), physical_triples=mass, certificates=len(cases)+n,
                branch_roots=sum(r['children']>0 for r in decisions),
                child_certificates=n, packet_sha256=sha256(packet).hexdigest(), decisions=decisions)


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('matrix',type=Path)
    ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    result=check(Checker(args.matrix),gzip.decompress((HERE/'completed/triples.json.gz').read_bytes()))
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+'\n')
    else:
        require(result==json.loads((HERE/'triples.json').read_bytes()),'Triple receipt changed')
    print(result['certificates'],'certificates exclude',result['physical_triples'],'fixed triples')
