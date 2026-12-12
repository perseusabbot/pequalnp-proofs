"""Test a 335-cell family with three exceptions, including two in area-16 maximal boxes."""
import argparse
from collections import Counter
from math import comb
import json
from pathlib import Path
import sys

from two_exceptions import HERE, check, digest, run


def report(notes):
    sys.path.insert(0, str(notes/'checkpoint-138'))
    import triples as t
    from replay import line

    triples, anchors, mass = t.assemble()
    boxes = t.six_rectangles()
    old = json.loads((notes/'checkpoint-138/triples.json').read_bytes())
    check(len(triples) == old['cases'] == 3394 and old['marked_pair_roots'] == anchors and
          old['physical_unordered_triples'] == mass == 267935185, 'Different triple inventory')
    fills = [t.covered_rows([t.unpack(w) for w in case[:3]]) for case in triples]
    board = t.prefix(boxes)
    inherited = board + ''.join(t.case(11, 0, -1, -1, [], -1, fill) for fill in fills)
    check(t.digest(inherited) == old['input_sha256'], 'Different triple coverage masks')

    # At each zero choose two small and one larger extension, or three small ones.
    hits = [Counter(), Counter()]
    number = [0, 0]
    for a, b in t.maximal_rectangles():
        area = a.bit_count() * b.bit_count()
        if area == 36:
            continue
        k = int(area > 16)
        number[k] += 1
        hits[k].update((i, j) for i in t.bits(a) for j in t.bits(b))
    check(number == [147, 24920] and len(hits[0]) == len(hits[1]) == 336, 'Extension counts differ')
    physical_holes = 0
    for cell in hits[0]:
        small = number[0] - hits[0][cell]
        large = number[1] - hits[1][cell]
        physical_holes += comb(small, 2)*large + comb(small, 3)

    content = board + str(len(fills))+'\n'+''.join(line(row) for row in fills)
    rows, audits = run(notes, content, profiles_only=True, small_pair=True)
    check(len(rows) == len(fills), 'Missing triple tests')
    for i, (row, fill) in enumerate(zip(rows, fills)):
        count = 336 - sum(m.bit_count() for m in fill)
        check(count > 0 and row == [i, count, 0, 0, 0, 0], f'Unexpected profile at triple {i}')
    return dict(maxima=11, representatives=len(triples), physical_unordered_triples=mass,
                physical_unordered_triples_with_hole=physical_holes,
                representative_hole_tests=sum(r[1] for r in rows), surviving_profiles=0,
                **audits, input_sha256=digest(content.encode()),
                source_sha256=digest((HERE/'two_exceptions.cpp').read_bytes()),
                inherited_solver_sha256=digest((notes/'checkpoint-138/degree_search.cpp').read_bytes()),
                counts_sha256=digest(json.dumps(rows, separators=(',', ':')).encode()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--notes', type=Path, default=HERE.parent)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = report(args.notes.resolve())
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    else:
        check(result == json.loads((HERE/'small-pair.json').read_bytes()), 'Different three-exception evidence')
    print(result['representatives'], 'representatives,', result['representative_hole_tests'],
          'hole tests, zero surviving profiles')
