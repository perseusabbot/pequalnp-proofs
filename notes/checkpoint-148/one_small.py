"""Exclude 335 cells with 11 maxima, one area-16 exception, and two larger exceptions."""
import argparse
from collections import Counter
import json
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from two_exceptions import HERE, check, digest


def inventory(t):
    pairs, _ = t.inventory()
    exceptional = {a | b << 21 for a,b in t.maximal_rectangles() if a.bit_count()*b.bit_count() < 36}
    small = {w for w in exceptional if t.area(w) == 16}
    larger = sorted(exceptional - small)
    check(len(small) == 147 and len(larger) == 24920, 'Incorrect maximal extensions')
    elements = t.group()

    def stabilizer(group, rectangle):
        labels = list(t.bits(rectangle))
        return [g for g in group if all(rectangle >> g[i] & 1 for i in labels)]

    def shape(w):
        return t.area(w), min(a.bit_count() for a in t.unpack(w))

    first = {}
    result = []
    weighted_pairs = twice_total = 0
    for a, b, count in pairs:
        if (a in small) == (b in small):
            continue
        if a not in first:
            first[a] = stabilizer(elements, a)
        both = stabilizer(first[a], b)
        check(len(first[a]) == count*len(both), 'Pair stabilizer differs')
        pair_mass = len(elements)//len(both)
        weighted_pairs += pair_mass
        moves = [t.perm_mask(g) for g in both]
        pivot = b if a in small else a
        key = shape(pivot)
        pool = {w for w in larger if w != pivot and shape(w) >= key}
        for w in larger:
            if w not in pool:
                continue
            orbit = {move(w) for move in moves}
            check(w in orbit and orbit <= pool, 'Third-member orbit differs')
            pool -= orbit
            result.append((a, b, w))
            # Different large shapes have one order. Equal shapes keep both.
            twice_total += (1 if shape(w) == key else 2) * pair_mass * len(orbit)
        check(not pool, 'Unexamined third members')
    check(weighted_pairs == len(small)*len(larger), 'Small/large pairs missing')
    physical = len(small)*comb(len(larger), 2)
    check(twice_total == 2*physical, 'Wrong physical count')
    hits = [Counter((i,j) for w in group for a,b in [t.unpack(w)]
                    for i in t.bits(a) for j in t.bits(b)) for group in (small, larger)]
    check(len(hits[0]) == len(hits[1]) == 336 and set(hits[0].values()) == {7} and
          set(hits[1].values()) == {1890}, 'Cell multiplicities differ')
    physical_holes = 336 * (len(small)-7) * comb(len(larger)-1890, 2)
    return result, physical, physical_holes


def build(notes, folder):
    # Replace only the previous entry point, leaving the checked solver class intact.
    old = (HERE/'two_exceptions.cpp').read_bytes()
    check(digest(old) == json.loads((HERE/'two-exceptions.json').read_bytes())['source_sha256'],
          'Base solver changed')
    entry = b'\nint main(int argc, char **argv) {'
    check(old.count(entry) == 1, 'Expected exactly one original entry point')
    source = old.split(entry)[0] + b'\n' + (HERE/'one_small.cpp').read_bytes()
    path = folder/'one_small.cpp'
    path.write_bytes(source)
    binary = folder/'one_small'
    subprocess.run(['c++', '-O3', '-Wno-return-type', '-std=c++20', '-I', str(notes/'checkpoint-147'),
                    str(path), '-o', str(binary)], check=True)
    return binary, digest(source)


def report(notes):
    sys.path.insert(0, str(notes/'checkpoint-138'))
    import triples as t
    import replay
    triples, physical, physical_holes = inventory(t)
    board = t.prefix(t.six_rectangles())
    data = board+str(len(triples))+'\n'+''.join(replay.line(row) for row in triples)
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        binary, source_digest = build(notes, folder)
        lines = subprocess.check_output([binary], input=data, text=True).splitlines()
        label, compared, nonempty = lines.pop().split()
        check(label == 'CHECKS' and int(compared) > int(nonempty) > 0, 'Missing profile audits')
        rows = [list(map(int, line.split())) for line in lines]
        check([r[0] for r in rows] == sorted({r[0] for r in rows}), 'Unordered decisions')
        for k, tested, viable, profiles, states in rows:
            check(0 <= k < len(triples) and 0 <= viable <= tested <= 336 and
                  states >= viable and profiles >= viable and (viable or not (profiles or states)),
                  'Invalid search counters')
        remaining = [r for r in rows if r[2]]
        # A full cover survives the relaxed profile test for every outside hole.
        # Only representatives with surviving profiles need this unrestricted check.
        full = []
        for k, *_ in remaining:
            fill = t.covered_rows([t.unpack(w) for w in triples[k]])
            full.append(replay.case(11, 0, -1, -1, [], -1, fill))
        original = replay.build(notes/'checkpoint-138/degree_search.cpp',folder)
        decisions = replay.excluded(replay.execute(original, board, full, 1), 2)
    return dict(maxima=11, representatives=len(triples), physical_unordered_triples=physical,
                physical_unordered_triples_with_hole=physical_holes,
                representatives_after_membership_bounds=len(rows),
                hole_tests_after_membership_bounds=sum(r[1] for r in rows),
                surviving_representatives=len(remaining), surviving_hole_tests=sum(r[2] for r in rows),
                total_profiles=sum(r[3] for r in rows), search_states=sum(r[4] for r in rows),
                compared_roots=int(compared), nonempty_comparisons=int(nonempty),
                full_cover_states=sum(r[0] for r in decisions),
                input_sha256=digest(data.encode()), compiled_source_sha256=source_digest,
                solver_sha256=digest((notes/'checkpoint-138/degree_search.cpp').read_bytes()),
                counts_sha256=digest(json.dumps(rows, separators=(',', ':')).encode()),
                fields=['triple_index','tested_holes','surviving_holes','profiles','states',
                        'full_cover_states','full_cover_profiles'],
                survivors=[r+counts for r, counts in zip(remaining, decisions, strict=True)])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--notes', type=Path, default=HERE.parent)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = report(args.notes.resolve())
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    else:
        check(result == json.loads((HERE/'one-small.json').read_bytes()), 'Recorded results differ')
    print(result['representatives'], 'representatives,', result['total_profiles'],
          'profiles,', result['search_states'], 'one-hole states,', result['full_cover_states'],
          'full-cover states')
