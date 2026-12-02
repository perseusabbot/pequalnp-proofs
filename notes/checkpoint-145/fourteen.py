"""Replay the last size-fourteen searches for the maximum triple (0, 1, 3)."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ENGINE = HERE.parent / 'checkpoint-142'
PREVIOUS = HERE.parent / 'checkpoint-144'
sys.path.insert(0, str(ENGINE))
from frontier import Board, controls, parsed, receipts, require, solver
from frontier_dual import certificates
from frontier_filter import rows


def report(fresh, checked_controls):
    prior = json.loads((PREVIOUS / 'fourteen.json').read_bytes())
    earlier = HERE.parent / 'checkpoint-143'
    known = (receipts(earlier / 'three.tsv').keys() | certificates(earlier / 'three-dual.json.gz').keys()
             | rows(ENGINE / 'completed14/three-filter.tsv').keys() | receipts(PREVIOUS / 'new-trees.tsv').keys())
    require(len(known) == prior['excluded'] and known.isdisjoint(fresh), 'Previous and new counts differ')
    result = []
    for row in prior['orbits']:
        orbit = row['orbit']
        count = sum(k == orbit for k, _ in known)
        new = [line for (k, _), line in fresh.items() if k == orbit]
        require(count == row['total_marks'] - row['remaining'], 'Previous orbit count differs')
        result.append(dict(orbit=orbit, maximum=row['maximum'], physical_triples=row['physical_triples'],
                           total_marks=row['total_marks'], previous_exclusions=count, new_exclusions=len(new),
                           remaining=row['remaining']-len(new), new_nodes=sum(parsed(line)[5] for line in new)))
    complete = [row for row in result if row['remaining'] == 0]
    return (dict(orbits=result, total_marks=prior['total_marks'], previous_exclusions=len(known),
                 new_exclusions=len(fresh), excluded=len(known)+len(fresh),
                 remaining=sum(row['remaining'] for row in result), complete_orbits=[row['orbit'] for row in complete],
                 physical_triples_in_complete_orbits=sum(row['physical_triples'] for row in complete),
                 new_search_nodes=sum(row['new_nodes'] for row in result), replayed_controls=checked_controls), known)


def replay(jobs):
    require(jobs > 0, 'A positive worker count is required')
    fresh = receipts(HERE / 'new-trees.tsv')
    with TemporaryDirectory() as tmp:
        board = Board(Path(tmp))
        masks, weights, marks = board.root(1)
        binary = Path(tmp) / 'search'
        subprocess.run(['c++', '-std=c++20', '-O3', '-Wno-return-type', str(ENGINE / 'frontier.cpp'),
                        '-o', str(binary)], check=True)
        summary, known = report(fresh, controls(board, binary))
        require(board.seeds[1] == [0, 1, 3, 30240] and len(marks) == summary['orbits'][1]['total_marks'],
                'Maximum triple inventory differs')
        require(fresh.keys() == {(1, mark) for mark in marks if (1, mark) not in known},
                'Journal must contain every remaining mark in this orbit')
        def check(mark):
            with solver(binary, board.path, 11, masks, weights) as search:
                row = search(mark)
            line = ' '.join([row[0], '1', row[1], str(marks[mark][0]), *row[2:]])
            require(line == fresh[1, mark] and parsed(line)[:4] == (1, mark, *marks[mark]),
                    f'Search differs for mark {mark}')
        marks_by_cost = sorted((mark for _, mark in fresh), key=lambda e: -parsed(fresh[1, e])[5])
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(check, marks_by_cost))
        return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    value = replay(args.jobs)
    require(value == json.loads((HERE / 'fourteen.json').read_bytes()), 'Published receipt differs')
    print(f"{value['new_exclusions']} trees across {value['new_search_nodes']} nodes, "
          f"{value['excluded']}/{value['total_marks']} marked cases excluded, {len(value['complete_orbits'])} complete orbits")
