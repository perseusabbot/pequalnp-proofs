"""Verify the one-hole search following any two maximal exceptional rectangles."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def inputs(notes):
    sys.path.insert(0, str(notes/'checkpoint-138'))
    import replay
    from rectangles import maximal_rectangles

    pairs, mass = replay.inventory()
    boxes = replay.six_rectangles()
    inherited = json.loads((notes/'checkpoint-138/pairs.json').read_bytes())
    old_digest = digest(json.dumps(pairs, separators=(',', ':')).encode())
    check(old_digest == inherited['inventory_sha256'] and len(pairs) == 2487 and
          mass == inherited['orientation_weighted_pairs'], 'Pair indexing differs')
    check(len(inherited['decisions']) == len(pairs) and
          all(a > 0 and b > 0 for a, b in inherited['decisions']), 'Missing full-cover decision')

    # Any three maximum rectangles that cover 15 local zeros cover all 16.
    # Furthermore a triple achieving this is attached to a unique row and
    # a unique column. Check both axes directly from the board.
    triples = []
    for side, domains in enumerate([replay.ROWS, [
        sum((m >> col & 1) << i for i, m in enumerate(replay.ROWS)) for col in range(21)
    ]]):
        complete = Counter()
        for i, domain in enumerate(domains):
            local = [j for j, box in enumerate(boxes) if box[side] >> i & 1]
            check(len(local) == 48 and domain.bit_count() == 16, 'Local inventory differs')
            for a, b, c in combinations(local, 3):
                union = boxes[a][1-side] | boxes[b][1-side] | boxes[c][1-side]
                check(union == domain or union.bit_count() <= 14, 'A triple misses just one zero')
                if union == domain:
                    complete[a,b,c] += 1
        check(len(complete) == 2016 and set(complete.values()) == {1}, 'Nonunique triple endpoint')
        triples.append(set(complete))
    prior = json.loads((notes/'checkpoint-147/one-hole-pairs.json').read_bytes())
    cases = prior['results']['fixed_first']['cases']
    check(triples[0] == triples[1] and len(cases) == 26 and
          sum(row['multiplicity'] for row in cases) == 2015 and prior['allowed_omissions'] == 1 and
          not prior['disjoint_pairs_only'], 'Two-triple evidence differs')

    # For each zero count the unordered pairs of maximal exceptions avoiding it.
    exceptional = set(maximal_rectangles()) - set(boxes)
    hits = Counter((i,j) for a,b in exceptional for i in replay.bits(a) for j in replay.bits(b))
    check(len(exceptional) == 25067 and len(hits) == 336, 'Exceptional inventory differs')
    physical = sum(comb(len(exceptional)-count, 2) for count in hits.values())
    fills = [replay.covered_rows(replay.pair_boxes(row)) for row in pairs]
    holes = [336-sum(x.bit_count() for x in fill) for fill in fills]
    content = replay.prefix(boxes) + str(len(pairs)) + '\n' + ''.join(replay.line(fill) for fill in fills)
    metadata = dict(maxima=12, physical_unordered_pairs=comb(len(exceptional), 2),
                    physical_unordered_pairs_with_hole=physical, representatives=len(pairs),
                    pair_inventory_sha256=old_digest, input_sha256=digest(content.encode()),
                    source_sha256=digest((HERE/'two_exceptions.cpp').read_bytes()),
                    inherited_solver_sha256=digest((notes/'checkpoint-138/degree_search.cpp').read_bytes()),
                    representative_hole_tests=sum(holes))
    return content, holes, metadata


def run(notes, content, profiles_only, small_pair=False):
    with TemporaryDirectory() as tmp:
        binary = Path(tmp)/'two_exceptions'
        subprocess.run(['c++', '-O3', '-std=c++20', '-Wno-return-type', '-I', str(notes/'checkpoint-147'),
                        str(HERE/'two_exceptions.cpp'), '-o', str(binary)], check=True)
        args = [binary]
        if small_pair:
            args.append('--small-pair')
        if profiles_only:
            args.append('--profiles-only')
        lines = subprocess.check_output(args, text=True, input=content).splitlines()
    label, audits, nonempty = lines.pop().split()
    check(label == 'CHECKS' and int(audits) > int(nonempty) >= 0, 'Missing profile comparison')
    check(small_pair or int(nonempty) > 0, 'No surviving pair profile was compared')
    rows = [list(map(int, line.split())) for line in lines]
    return rows, dict(compared_roots=int(audits), nonempty_comparisons=int(nonempty))


def summarize(rows, holes, audits, metadata):
    check(len(rows) == len(holes), 'Missing decisions')
    for i, (row, count) in enumerate(zip(rows, holes)):
        k, n, survived, profiles, peak, states = row
        check((k, n) == (i, count) and 0 <= survived <= n and survived <= profiles <= survived*peak and
              0 <= peak <= profiles and states >= survived and (survived or (not peak and not states)),
              f'Invalid decision counts at representative {i}')
    return dict(**metadata, **audits, surviving_representatives=sum(r[2] > 0 for r in rows),
                surviving_hole_tests=sum(r[2] for r in rows), total_profiles=sum(r[3] for r in rows),
                largest_profile_count=max(r[4] for r in rows), search_states=sum(r[5] for r in rows),
                fields=['pair_index', 'holes', 'surviving_holes', 'profiles', 'largest_profile_count', 'states'],
                decisions=rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--notes', type=Path, default=HERE.parent)
    parser.add_argument('--replay', action='store_true', help='Repeat all residual searches after profile filtering')
    parser.add_argument('--output', type=Path, help='Save a newly computed result after full replay')
    args = parser.parse_args()
    if args.output and not args.replay:
        parser.error('--output requires --replay')
    notes = args.notes.resolve()
    content, holes, metadata = inputs(notes)
    rows, audits = run(notes, content, not args.replay)
    if not args.output:
        old = json.loads((HERE/'two-exceptions.json').read_bytes())
        if not args.replay:
            check(len(rows) == len(old['decisions']), 'Decision count differs')
            for row, prior in zip(rows, old['decisions']):
                check(row[:-1] == prior[:-1] and row[-1] == 0, 'Regenerated profiles differ')
                row[-1] = prior[-1]
    receipt = summarize(rows, holes, audits, metadata)
    if args.output:
        args.output.write_text(json.dumps(receipt, indent=2)+'\n')
    else:
        check(receipt == old, 'Evidence differs')
    print('Full replay' if args.replay else 'Profile replay with archived search counts',
          receipt['representative_hole_tests'], 'hole tests,', receipt['total_profiles'], 'profiles,',
          receipt['search_states'], 'search states')
