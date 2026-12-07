"""Test every pair of distinct row-covering triples in an arbitrary size-14 cover."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'checkpoint-136'
sys.path.insert(0, str(HERE.parent / 'checkpoint-137'))
from rectangles import COLS, ROWS, covered_rows, group, perm_mask, require, six_rectangles
from windows import controls
from repairs import SEED


def local_triples(boxes, axis):
    result = []
    for i, domain in enumerate((ROWS, COLS)[axis]):
        local = [j for j, b in enumerate(boxes) if b[axis] >> i & 1]
        triples = set()
        for a, b, c in combinations(local, 3):
            union = boxes[a][1-axis] | boxes[b][1-axis] | boxes[c][1-axis]
            require(union == domain or union.bit_count() <= 14, 'A triple misses just one cell of its row or column')
            if union == domain:
                triples.add((a, b, c))
        require(len(local) == 48 and len(triples) == 96, 'Unexpected triples at a label')
        result.append(triples)
    return result


def image(action, triple):
    return tuple(sorted(action[t] for t in triple))


def actions(boxes, elements):
    words = {a | b << 21: j for j, (a, b) in enumerate(boxes)}
    for g in elements:
        move = perm_mask(g)
        yield [words[move(w)] for w in words]


def orbit_of(seed, generators):
    todo = [seed]
    seen = {seed}
    for triple in todo:
        for g in generators:
            value = image(g, triple)
            if value not in seen:
                seen.add(value)
                todo.append(value)
    return seen


def split(universe, motions):
    orbits = []
    remaining = set(universe)
    while remaining:
        seed = min(remaining)
        part = motions(seed)
        require(seed in part and part <= remaining, 'Orbit partition fails')
        remaining -= part
        orbits.append((*seed, len(part)))
    return orbits


def classify(boxes, cross_check):
    row = local_triples(boxes, 0)
    col = local_triples(boxes, 1)
    universe = set.union(*row)
    first = min(row[0])
    elements = group()
    require(len(universe) == 21*96 and universe == set.union(*col), 'Row and column triples differ')
    require(orbit_of(first, list(actions(boxes, elements[1:5]))) == universe,
            'Cannot normalize the first triple')
    if cross_check:
        axis = [g for g in elements if g[0] < 21]
        require(len({(g[0], g[1]) for g in axis}) == 420, 'Cannot normalize two rows')
        row_stab = list(actions(boxes, (g for g in axis if g[0] == 0)))
        pair_stab = list(actions(boxes, (g for g in axis if (g[0], g[1]) == (0, 1))))
        same = split(combinations(sorted(row[0]), 2), lambda ab: {
            tuple(sorted((image(g, ab[0]), image(g, ab[1])))) for g in row_stab})
        different = split(product(row[0], row[1]), lambda ab: {
            (image(g, ab[0]), image(g, ab[1])) for g in pair_stab})
        require(sum(n for _, _, n in same) == comb(96, 2) and
                sum(n for _, _, n in different) == 96**2, 'Wrong fixed-row multiplicities')
        return {'same_row': same, 'different_rows': different}

    j, = [j for j, family in enumerate(col) if first in family]
    endpoints = {0, j+21}
    candidates = (g for g in elements if {g[0], g[j+21]} == endpoints)
    stabilizer = [g for g in actions(boxes, candidates) if image(g, first) == first]
    require(len(elements) == len(universe) * len(stabilizer), 'Incomplete triple stabilizer')
    fixed = split(((first, b) for b in universe if b != first),
                  lambda ab: {(first, image(g, ab[1])) for g in stabilizer})
    require(sum(n for _, _, n in fixed) == len(universe)-1, 'Incomplete pair classification')
    return {'fixed_first': fixed}


def completion(binary, boxes, case, one_hole):
    a, b, multiplicity = case
    forced = sorted(set(a) | set(b))
    remaining = 14-len(forced)
    keep = (1 << len(forced))-1
    seed = [boxes[j] for j in forced] + [(0, 0)] * remaining
    data = [f'21 14 {remaining}', ' '.join(map(str, ROWS)),
            *(f'{r} {c}' for r, c in seed), f'{keep} {int(one_hole)}']
    line = subprocess.check_output([binary], input='\n'.join(data)+'\n', text=True)
    verdict, mask, states = line.split()
    require(verdict == 'EXCLUDED' and int(mask) == keep and int(states) >= 0,
            f'Unexpected completion verdict for {a}, {b}: {line}')
    return dict(first=list(a), second=list(b), multiplicity=multiplicity,
                forced=forced, remaining_slots=remaining, search_states=int(states))


def near_witness(boxes):
    selected = set(map(tuple, SEED))
    ids = {i for i, box in enumerate(boxes) if box in selected}
    covered = covered_rows(selected)
    holes = [(i, j) for i, r in enumerate(ROWS) for j in range(21) if (r & ~covered[i]) >> j & 1]
    triples = sorted(t for row in local_triples(boxes, 0) for t in row if set(t) <= ids)
    require(len(selected) == 14 and len(holes) == 2 and len(triples) == 6, 'Near witness differs')
    require(any(set(a).isdisjoint(b) for a, b in combinations(triples, 2)) and
            any(set(a) & set(b) for a, b in combinations(triples, 2)), 'Missing kind of triple pair')
    return dict(rectangles=14, covered_cells=334, holes=holes, covering_triples=triples)


def check(jobs, cross_check, one_hole, disjoint_only):
    require(jobs >= 1, 'Specify a positive worker count')
    boxes = six_rectangles()
    require(len(boxes) == 168, 'Wrong maximum rectangle inventory')
    cases = classify(boxes, cross_check)
    if disjoint_only:
        cases = {name: [case for case in rows if set(case[0]).isdisjoint(case[1])]
                 for name, rows in cases.items()}
    result = {}
    with TemporaryDirectory() as folder:
        binary = Path(folder)/'window'
        source = OLD/'window.cpp'
        subprocess.run(['c++', '-O3', '-std=c++20', str(source), '-o', str(binary)], check=True)
        controls(binary)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for name, group_cases in cases.items():
                rows = list(pool.map(lambda case: completion(binary, boxes, case, one_hole), group_cases))
                result[name] = dict(cases=rows, search_states=sum(r['search_states'] for r in rows))
    if one_hole:
        witness = near_witness(boxes)
        return dict(triples=2016, allowed_omissions=1, disjoint_pairs_only=disjoint_only,
                    witness=witness, results=result)
    return dict(triples=2016, unordered_pairs=comb(2016, 2),
                search_source_sha256=sha256(source.read_bytes()).hexdigest(), results=result)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cross-check', action='store_true', help='Classify an independent way by the two row labels')
    ap.add_argument('--one-hole', action='store_true', help='Allow one of the 336 cells to be omitted')
    ap.add_argument('--disjoint-only', action='store_true', help='Check pairs having six distinct rectangles')
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--output', type=Path)
    opts = ap.parse_args()
    if opts.disjoint_only and not opts.one_hole or opts.cross_check and opts.one_hole:
        ap.error('The one-hole run uses the fixed-first classification and optionally disjoint pairs')
    result = check(opts.jobs, opts.cross_check, opts.one_hole, opts.disjoint_only)
    if opts.output:
        opts.output.write_text(json.dumps(result, indent=2)+'\n')
    else:
        name = 'triple-pair-crosscheck.json' if opts.cross_check else 'triple-pairs.json'
        if opts.one_hole:
            name = 'one-hole-disjoint.json' if opts.disjoint_only else 'one-hole-pairs.json'
        require(json.loads(json.dumps(result)) == json.loads((HERE/name).read_bytes()), 'Published results differ')
    for name, row in result['results'].items():
        print(name, len(row['cases']), 'classes,', row['search_states'], 'search states')
