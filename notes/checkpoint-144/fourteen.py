"""Replay every new size-fourteen search tree and count the remaining marked cases."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / 'checkpoint-142'
LAST = HERE.parent / 'checkpoint-143'
sys.path.insert(0, str(PRIOR))
from frontier import Board, controls, parsed, receipts, require, solver
from frontier_dual import certificates
from frontier_filter import rows


def replay(jobs):
    require(jobs > 0, 'A positive number of workers is required')
    prior = json.loads((LAST / 'three.json').read_bytes())
    previous = (receipts(LAST / 'three.tsv').keys() | certificates(LAST / 'three-dual.json.gz').keys()
                | rows(PRIOR / 'completed14/three-filter.tsv').keys())
    fresh = receipts(HERE / 'new-trees.tsv')
    require(len(previous) == prior['excluded_marked_representatives'] and previous.isdisjoint(fresh),
            'A marked representative is missing or was counted twice')
    with TemporaryDirectory() as tmp:
        temp = Path(tmp)
        board, binary = Board(temp), temp / 'frontier'
        subprocess.run(['c++', '-std=c++20', '-O3', '-Wno-return-type', str(PRIOR / 'frontier.cpp'),
                        '-o', str(binary)], check=True)
        checks = controls(board, binary)
        # Construct and validate the twenty orbits before replaying their searches in parallel.
        roots = [board.root(i) for i in range(20)]

        result = []
        batches = []
        for i, (_, _, marks) in enumerate(roots):
            old = {e for j, e in previous if j == i}
            new = sorted(e for j, e in fresh if j == i)
            initial = prior['orbits'][i]
            require(initial['orbit'] == i and initial['marks'] == len(marks) and
                    initial['excluded'] == len(old) and (old | set(new)) <= marks.keys(), 'Orbit inventory differs')
            result.append(dict(orbit=i, maximum=board.seeds[i][:-1], physical_triples=board.seeds[i][-1],
                               total_marks=len(marks), previous_exclusions=len(old), new_exclusions=len(new),
                               remaining=len(marks)-len(old)-len(new), new_nodes=0))
            for start in range(0, len(new), 6):
                batches.append((i, new[start:start+6]))

        def check(batch):
            i, labels = batch
            masks, weights, marks = roots[i]
            states = 0
            with solver(binary, board.path, 11, masks, weights) as search:
                for e in labels:
                    row = search(e)
                    line = ' '.join([row[0], str(i), row[1], str(marks[e][0]), *row[2:]])
                    require(line == fresh[i, e], f'Tree differs for orbit {i}, mark {e}')
                    states += parsed(line)[5]
            return i, states

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for i, states in pool.map(check, batches):
                result[i]['new_nodes'] += states
    require(sum(r['new_exclusions'] for r in result) == len(fresh), 'Unreplayed tree')
    complete = [r for r in result if r['remaining'] == 0]
    return dict(orbits=result, total_marks=sum(r['total_marks'] for r in result),
                previous_exclusions=len(previous), new_exclusions=len(fresh), excluded=len(previous)+len(fresh),
                remaining=sum(r['remaining'] for r in result), complete_orbits=[r['orbit'] for r in complete],
                physical_triples_in_complete_orbits=sum(r['physical_triples'] for r in complete),
                new_search_nodes=sum(r['new_nodes'] for r in result), replayed_controls=checks)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--output', type=Path, help='Write the recomputed receipt to this path')
    args = parser.parse_args()
    result = replay(args.jobs)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    else:
        require(result == json.loads((HERE / 'fourteen.json').read_bytes()), 'Published receipt differs')
    print(f"{result['new_exclusions']} new trees reproduced across {result['new_search_nodes']} nodes, "
          f"{result['excluded']} of {result['total_marks']} marked cases excluded, "
          f"{len(result['complete_orbits'])} complete triple orbits")
