"""Replay the size-fourteen marked trees for the maximum triple (1, 2, 5)."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ORBIT = 6


def previous_chapter(notes):
    path = notes / 'checkpoint-145' / 'fourteen.py'
    spec = importlib.util.spec_from_file_location('fourteen_145', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def replay(notes, jobs, sample=None):
    previous = previous_chapter(notes)
    from frontier import Board, controls, parsed, receipts, require, solver

    require(jobs > 0 and (sample is None or sample > 0), 'Worker count and sample size must be positive')
    earlier_trees = receipts(previous.HERE / 'new-trees.tsv')
    prior, known = previous.report(earlier_trees, 3)
    require(prior == json.loads((previous.HERE / 'fourteen.json').read_text()),
            'Inherited summary disagrees with the earlier journals')
    known |= earlier_trees.keys()
    fresh = receipts(HERE / 'new-trees.tsv')
    require(fresh and known.isdisjoint(fresh), 'Empty or duplicate journal')
    with TemporaryDirectory() as tmp:
        board = Board(Path(tmp))
        masks, weights, marks = board.root(ORBIT)
        previous_orbit = prior['orbits'][ORBIT]
        require(board.seeds[ORBIT] == [*previous_orbit['maximum'], previous_orbit['physical_triples']]
                == [1, 2, 5, 20160] and len(marks) == previous_orbit['total_marks'], 'Unexpected triple or inventory')
        remaining = {(ORBIT, mark) for mark in marks if (ORBIT, mark) not in known}
        require(len(remaining) == previous_orbit['remaining'] and fresh.keys() == remaining,
                'Journal must contain all previously outstanding marked rectangles for this triple')
        binary = Path(tmp) / 'frontier'
        subprocess.run(['c++', '-O3', '-Wno-return-type', '-std=c++20',
                        str(previous.ENGINE / 'frontier.cpp'), '-o', str(binary)], check=True)
        control_count = controls(board, binary)

        def check(mark):
            with solver(binary, board.path, 11, masks, weights) as search:
                row = search(mark)
            line = ' '.join([row[0], str(ORBIT), row[1], str(marks[mark][0]), *row[2:]])
            require(line == fresh[ORBIT, mark] and parsed(line)[:4] == (ORBIT, mark, *marks[mark]),
                    f'Marked search differs for {mark}')

        ordered = sorted((mark for _, mark in fresh), key=lambda mark: (parsed(fresh[ORBIT, mark])[5], mark))
        for mark in ordered:
            require(parsed(fresh[ORBIT, mark])[:4] == (ORBIT, mark, *marks[mark]), f'Unexpected mark {mark}')
        longest_first = list(reversed(ordered[:sample]))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(check, longest_first))
        print(f"Repeated {len(longest_first)}/{len(fresh)} searches and {control_count} controls")

    orbits = []
    for row in prior['orbits']:
        orbit = row['orbit']
        nodes = [parsed(line)[5] for (i, _), line in fresh.items() if i == orbit]
        count = sum(i == orbit for i, _ in known)
        require(count == row['total_marks'] - row['remaining'], f'Inherited orbit count differs for {orbit}')
        orbits.append(dict(orbit=orbit, maximum=row['maximum'], physical_triples=row['physical_triples'],
                           total_marks=row['total_marks'], previous_exclusions=count, new_exclusions=len(nodes),
                           remaining=row['remaining'] - len(nodes), new_nodes=sum(nodes)))
    complete = [r for r in orbits if r['remaining'] == 0]
    return dict(orbits=orbits, total_marks=prior['total_marks'], previous_exclusions=len(known),
                new_exclusions=len(fresh), excluded=len(known) + len(fresh),
                remaining=sum(r['remaining'] for r in orbits), complete_orbits=[r['orbit'] for r in complete],
                physical_triples_in_complete_orbits=sum(r['physical_triples'] for r in complete),
                new_search_nodes=sum(r['new_nodes'] for r in orbits), replayed_controls=control_count)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--notes', type=Path, default=HERE.parent, help='Parent of earlier checkpoint directories')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--sample', type=int, help='Repeat only the indicated number of shortest trees')
    parser.add_argument('--output', type=Path, help='Write the recomputed summary to this path')
    args = parser.parse_args()
    result = replay(args.notes, args.jobs, args.sample)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    elif result != json.loads((HERE / 'fourteen.json').read_text()):
        sys.exit('Published size-fourteen summary differs')
    print(f"{result['new_exclusions']} marked trees in the journal, {result['new_search_nodes']} nodes, "
          f"{result['excluded']}/{result['total_marks']} marks excluded")
