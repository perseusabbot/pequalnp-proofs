"""Check size thirteen with four through thirteen maximum rectangles, using quartet weights."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np
from scipy.sparse import csr_matrix

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'checkpoint-140'))
from input_data import ROWS, geometry, require
from rectangles import bits, covered_rows, maximal_rectangles, six_rectangles
from weights import PIN


def board_data(matrix):
    require(sha256(matrix.read_bytes()).hexdigest() == PIN, 'Unexpected upstream board file')
    cells = [(r, c) for r, row in enumerate(ROWS) for c in bits(row)]
    index = {pair: i for i, pair in enumerate(cells)}
    maximum = six_rectangles()
    ordinary = sorted(maximal_rectangles() - set(maximum))
    require(len(maximum) == 168 and len(ordinary) == 25067, 'Maximal rectangle inventory differs')
    entries = [[index[r, c] for r in bits(a) for c in bits(b)] for a, b in ordinary]
    counts = [len(row) for row in entries]
    matrix = csr_matrix((np.ones(sum(counts), dtype=np.int64), np.concatenate(entries),
                         np.cumsum([0, *counts])), shape=(25067, 336))
    return maximum, cells, index, matrix


def emit_weights(path, maximum, cells, ordinary):
    raw = gzip.decompress((HERE.parent / 'checkpoint-141/completed/four-weights.json.gz').read_bytes())
    data = json.loads(raw)
    require(len(data) == 235, 'Missing quartet weights')
    with path.open('w') as output:
        for ids, vectors, _ in data:
            weights = vectors[0]
            require(len(weights) == len(cells) and all(type(x) is int and 0 <= x <= 1000000 for x in weights),
                    'Malformed nonnegative integer weights')
            filled = covered_rows([maximum[h] for h in ids])
            require(all(w == 0 for w, (r, c) in zip(weights, cells) if filled[r] >> c & 1),
                    'Root weight uses a cell already covered')
            cap = int((ordinary @ weights).max())
            require(sum(weights) > 9 * cap, 'Four-rectangle root fails')
            print(*ids, cap, *weights, file=output)
    return sha256(raw).hexdigest()


def check_terminal(case, maximum, index, ordinary):
    ids = tuple(case['maximum'])
    require(4 <= len(ids) <= 13 and ids == tuple(sorted(set(ids)))
            and all(0 <= h < 168 for h in ids), 'Invalid residual')
    filled = covered_rows([maximum[h] for h in ids])
    def remains(p, q):
        return (p, q) in index and not (filled[p] >> q & 1)
    if 'clique' in case:
        points = [tuple(pair) for pair in case['clique']]
        require(len(set(points)) == len(points) == 14 - len(ids) and all(remains(*p) for p in points),
                'Wrong incompatible cell family')
        require(all(not (ROWS[p] >> b & ROWS[a] >> q & 1) for (p, q), (a, b) in combinations(points, 2)),
                'Two listed cells can share a rectangle')
        return ids, 'clique'
    weights = np.zeros(len(index), dtype=np.int64)
    for p, q, w in case['positive_weights']:
        require(remains(p, q) and type(w) is int and 0 < w <= 1000000 and weights[index[p, q]] == 0,
                'Invalid residual weight')
        weights[index[p, q]] = w
    cap = int((ordinary @ weights).max())
    require(int(weights.sum()) > (13 - len(ids)) * cap, 'Residual weight does not exclude a cover')
    return ids, 'weight'


def check(matrix, folder):
    maximum, cells, index, ordinary = board_data(matrix)
    board, weights = folder / 'board', folder / 'weights'
    board.write_text(geometry())
    root_sha = emit_weights(weights, maximum, cells, ordinary)
    terminal = [check_terminal(case, maximum, index, ordinary)
                for case in json.loads((HERE / 'weight-terminals.json').read_bytes())]
    witnesses = dict(terminal)
    require(len(terminal) == len(witnesses), 'Duplicate residual certificate')
    binary = folder / 'weight_search'
    subprocess.run(['c++', '-O3', '-std=c++20', str(HERE / 'weight_search.cpp'), '-o', str(binary)], check=True)
    log = subprocess.check_output([binary, board, weights], text=True)
    rows = {size: {} for size in range(4, 14)}
    residuals = {}
    for line in log.splitlines():
        kind, size, *items = line.split()
        size = int(size)
        if kind == 'ROOT':
            orbit, nodes, leaves, pending = map(int, items)
            require(orbit not in rows[size] and 0 <= orbit < 235 and 0 <= pending <= leaves and nodes >= 0,
                    'Invalid quartet report')
            rows[size][orbit] = nodes, leaves, pending
        else:
            require(kind == 'RESIDUAL', 'Unknown search output')
            count, *ids = map(int, items)
            key = tuple(ids)
            require(key not in residuals and len(key) == size and count > 0, 'Invalid residual output')
            residuals[key] = count
    require(residuals.keys() == witnesses.keys(), 'Surviving families and checked terminal certificates differ')
    strata = []
    for size, records in rows.items():
        require(len(records) == 235, 'Missing quartet root')
        nodes, leaves, pending = map(sum, zip(*records.values()))
        keys = [key for key in residuals if len(key) == size]
        require(pending == sum(residuals[key] for key in keys), 'Residual multiplicity mismatch')
        strata.append(dict(maxima=size, extra_exceptional_budget=13-size, roots=len(records),
                           search_nodes=nodes, weighted_union_leaves=leaves, pending_before_terminals=pending,
                           distinct_terminal_families=len(keys)))
    return dict(pinned_board_sha256=PIN, inherited_four_packet_sha256=root_sha,
                terminal_kind_counts=dict(sorted(Counter(witnesses.values()).items())), strata=strata,
                exact_output_sha256=sha256(log.encode()).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        result = check(args.matrix, Path(temp))
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    else:
        require(result == json.loads((HERE / 'weight-search.json').read_bytes()), 'Recorded search differs')
    print('All ten maximum-count strata excluded;', sum(row['search_nodes'] for row in result['strata']),
          'search nodes;', sum(result['terminal_kind_counts'].values()), 'terminal certificates')
