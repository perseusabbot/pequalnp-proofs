"""Certify the fractional minimum after one forced largest exceptional rectangle."""
from fractions import Fraction
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from single import Board, HERE, bits, require, sparse


def word(box):
    a, b = box
    return a | b << 21


def orbits(board, anchor):
    """Use the full stabilizer, including correlations if they fix the anchor."""
    a, b = board.other[anchor]
    require(sorted([a.bit_count(), b.bit_count()]) == [4, 7], 'Unexpected anchor')
    largest = {word((x, y)) for x, y in board.other if x.bit_count()*y.bit_count() == 28}
    fixed = word((a, b))
    images = board.image(fixed)
    require(set(map(int, images)) == largest, 'Area 28 must be one orbit')
    group = [board.group[i] for i in np.flatnonzero(images == fixed)]
    require(len(group)*len(largest) == len(board.group), 'Orbit size mismatch')
    left = set(range(336)) - {board.cell_ids[i, j] for i in bits(a) for j in bits(b)}
    cells = []
    while left:
        u = min(left)
        r, c = board.cells[u]
        orbit = set()
        for g in group:
            x, y = sorted((g[r], g[c+21]))
            orbit.add(board.cell_ids[x, y-21])
        require(u in orbit and orbit <= left, 'Bad cell orbit')
        cells.append(sorted(orbit))
        left -= orbit
    boxes = {}
    left = set(range(len(board.other)))
    for e, box in enumerate(board.other):
        if e in left:
            labels = list(bits(word(box)))
            orbit = {board.index[sum(1 << g[t] for t in labels)] for g in group}
            require(e in orbit and orbit <= left, 'Bad rectangle orbit')
            boxes[e] = sorted(orbit)
            left -= orbit
    require(not left and sum(map(len, cells)) == 308, 'Incomplete orbit partition')
    return len(largest), len(group), cells, boxes


def verify(board, details=False):
    cert = json.loads((HERE/'anchor-weights.json').read_bytes())
    anchor = cert['anchor']
    count, order, cells, boxes = orbits(board, anchor)
    mat = sparse(board)
    dual = np.zeros(336, dtype=np.int64)
    for orbit, w in zip(cells, cert['weights'], strict=True):
        require(type(w) is int and 0 < w <= 10**7, 'Invalid weight')
        dual[orbit] = w
    loads = mat @ dual
    cap, scale = cert['capacity'], cert['denominator']
    require(cap == int(loads.max()) and loads[anchor] == 0 and scale > 0, 'Bad capacity')
    mass = int(dual.sum())
    cost = Fraction(mass, cap)
    hit = [Fraction(0)] * 336
    total = Fraction(0)
    for e, numerator in cert['cover']:
        value = Fraction(numerator, scale)
        require(value > 0 and e != anchor, 'Invalid coefficient')
        total += value
        share = value / len(boxes[e])
        for j in boxes[e]:
            for u in mat.indices[mat.indptr[j]:mat.indptr[j+1]]:
                hit[u] += share
    require(all(hit[u] == 1 for orbit in cells for u in orbit), 'Cover does not match')
    require(total == cost, 'Primal and dual disagree')
    marks = []
    for e, orbit in boxes.items():
        require(np.all(loads[orbit] == loads[e]), 'Nonconstant load')
        if 13*int(loads[e]) >= mass:
            marks.append(e)
    eligible = int((13*loads >= mass).sum())
    require(sum(len(boxes[e]) for e in marks) == eligible, 'Missing heavy companion')
    report = dict(anchor=anchor, area_28_count=count, stabilizer=order,
                residual_orbit_sizes=list(map(len, cells)), exceptional_orbits=len(boxes),
                weight=mass, capacity=cap, fractional_minimum=str(cost),
                eligible_rectangles=eligible, marked_orbits=len(marks), representatives=marks)
    return (report, mat, dual, loads, boxes) if details else report


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        print(json.dumps(verify(Board(Path(tmp))), indent=2))
