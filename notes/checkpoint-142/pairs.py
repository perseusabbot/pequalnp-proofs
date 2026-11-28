"""Verify the two-maximum size-thirteen weight certificates on the pinned board."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'checkpoint-140'))
from weights import Checker, require


def check(checker, packet):
    cases = json.loads(packet)
    mass = checker.complete_maximum_orbits(cases, 2)
    box_index = {box: index for index, box in enumerate(checker.other)}
    require(len(cases) == 4 and mass == 14028, 'Unexpected maximum-pair census')
    decisions = []

    def loads(raw, holes):
        require(len(raw) == 336 and all(type(x) is int and 0 <= x <= 1_000_000 for x in raw),
                'Weights must be nonnegative bounded integers on the board')
        weight = np.array(raw, dtype=np.int64)
        require(not weight[~holes].any(), 'A covered cell has positive weight')
        return weight, int(weight.sum()), checker.loads(weight)

    for case in cases:
        holes = np.ones(336, dtype=bool)
        elements = checker.group
        for i in case['maximum']:
            box = checker.maximum[i]
            holes[checker.box_cells(box)] = False
            elements = checker.fixing(elements, box)
        root_w, total, load = loads(case['w'], holes)
        require(total > 0, 'A root certificate has no weight')
        checker.invariant(elements, root_w)
        candidates = set(map(int, np.flatnonzero(11 * load >= total)))
        marks = len(candidates)
        margins = []
        for raw_box, w in case['children']:
            box = tuple(raw_box)
            i = box_index.get(box)
            require(i in candidates, 'Repeated orbit or ineligible marked rectangle')
            orbit = checker.orbit(elements, i)
            require(i in orbit and orbit <= candidates, 'Incomplete or ineligible orbit')
            candidates -= orbit
            residual = holes.copy()
            residual[checker.box_cells(box)] = False
            _, needed, supply = loads(w, residual)
            margin = needed - 10 * int(supply.max())
            require(margin > 0, 'Ten ordinary rectangles pass a terminal weight')
            margins.append(margin)
        require(not candidates, 'A possible marked rectangle has no certificate')
        decisions.append(dict(maximum=case['maximum'], eligible_rectangles=marks,
                              child_orbits=len(margins), minimum_child_margin=min(margins, default=None),
                              root_weight=total, root_cap=int(load.max())))

    return dict(pair_orbits=len(cases), physical_pairs=mass,
                eligible_rectangles=sum(d['eligible_rectangles'] for d in decisions),
                unconditional_children=sum(d['child_orbits'] for d in decisions),
                packet_sha256=sha256(packet).hexdigest(), decisions=decisions)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = check(Checker(args.matrix), gzip.decompress((HERE / 'pairs.json.gz').read_bytes()))
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    else:
        require(result == json.loads((HERE / 'pairs.json').read_bytes()), 'Pair receipt differs')
    print(result['unconditional_children'], 'unconditional child certificates exclude',
          result['physical_pairs'], 'maximum pairs at size thirteen')
