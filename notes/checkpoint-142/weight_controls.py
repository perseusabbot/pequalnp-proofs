"""Compare the production quartet brancher with exhaustive subsets on small real-board domains."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

from weight_search import HERE, board_data, check_terminal, emit_weights, geometry, require
from weights import Checker

# The harness replaces only the executable entry point. It calls Search::branch with
# the real geometry, orbit index, cell weights, and overlap accounting. We vary the
# first pruning threshold and can activate a second quartet threshold in isolation.
HARNESS = r"""
int main(int argc, char **argv) {
    try {
        require(argc == 3, "Expected board and weight files");
        Geometry board(argv[1]);
        Quartets quartets(board);
        Search search(board, quartets, argv[2]);
        int id, root, left, need, secondary, target, count;
        while (std::cin >> id >> root >> left >> need >> secondary >> target >> count) {
            search.root = root;
            search.size = 4 + left;
            search.nodes = search.leaves = search.pending = 0;
            search.residual.clear();
            for (auto &weight : search.weights) {
                weight.total = 0;
                weight.cap = 0;
            }
            if (secondary >= 0) search.weights[secondary].total = target;
            const auto &base = quartets.orbits[root].base;
            std::copy(base.begin(), base.end(), search.chosen.begin());
            std::vector<Candidate> options;
            for (int i = 0; i < count; ++i) {
                int h;
                std::cin >> h;
                options.push_back({search.weights[root].load[h], h});
            }
            std::sort(options.begin(), options.end());
            Mask uncovered;
            uncovered.fill(~Word{0});
            search.branch(options, uncovered, left, need);
            std::cout << "CASE " << id << ' ' << search.leaves << ' ' << search.pending << '\n';
            for (const auto &[labels, multiplicity] : search.residual) {
                std::cout << "FAMILY " << id << ' ' << multiplicity;
                for (int h : labels) std::cout << ' ' << h;
                std::cout << '\n';
            }
        }
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
"""


def terminal_controls(checker, ordinary):
    counts = Counter()
    cases = json.loads((HERE/'weight-terminals.json').read_bytes())
    for case in cases:
        ids = case['maximum']
        covered = set().union(*(checker.box_cells(checker.maximum[h]) for h in ids))
        holes = set(range(len(checker.cells))) - covered
        w = np.zeros(len(checker.cells), dtype=np.int64)
        if 'clique' in case:
            points = [checker.coords[tuple(p)] for p in case['clique']]
            require(len(set(points)) == 14 - len(ids) and set(points) <= holes, 'Invalid clique domain')
            w[points] = 1
            # A clique has at most one chosen cell in every legal rectangle.
            require(checker.loads(w).max() == 1 and
                    max(w[checker.box_cells(b)].sum() for b in checker.maximum) <= 1,
                    'Two proposed clique cells fit together')
            pair = next(intersection for b in checker.other
                        if len(intersection := sorted(holes.intersection(checker.box_cells(b)))) >= 2)[:2]
            counterfeit = pair + sorted(holes.difference(pair))[:len(points) - 2]
            bad = dict(maximum=ids, clique=[checker.cells[i] for i in counterfeit])
            reason = 'Two listed cells can share a rectangle'
            kind = 'clique'
        else:
            for p, q, v in case['positive_weights']:
                i = checker.coords[p, q]
                require(i in holes and w[i] == 0 and v > 0, 'Invalid terminal weight support')
                w[i] = v
            require(w.sum() > (13 - len(ids)) * checker.loads(w).max(), 'Terminal fails independent closure check')
            p, q = checker.cells[min(holes)]
            bad = dict(maximum=ids, positive_weights=[[p, q, 1]])
            reason = 'Residual weight does not exclude a cover'
            kind = 'weight'
        require(check_terminal(case, checker.maximum, checker.coords, ordinary) == (tuple(ids), kind),
                'Production terminal checker rejected a valid certificate')
        try:
            check_terminal(bad, checker.maximum, checker.coords, ordinary)
        except ValueError as err:
            require(str(err) == reason, 'Counterfeit did not reach its mathematical test')
        else:
            raise ValueError('Production terminal checker accepted a counterfeit')
        counts[kind] += 1
    return dict(sorted(counts.items()))


def check(matrix, folder):
    board, weights = folder/'board', folder/'weights'
    maximum, cells, _, ordinary = board_data(matrix)
    board.write_text(geometry())
    emit_weights(weights, maximum, cells, ordinary)
    rows = [list(map(int, line.split())) for line in weights.read_text().splitlines()]
    bases = [tuple(row[:4]) for row in rows]
    vectors = [row[5:] for row in rows]
    checker = Checker(matrix)
    require(maximum == checker.maximum and cells == checker.cells, 'Independent board enumerations differ')
    terminal = terminal_controls(checker, ordinary)
    sets = [set(checker.box_cells(b)) for b in maximum]

    @lru_cache(maxsize=None)
    def union_mass(root, labels):
        # Count each cell directly, independently of recursive marginal gains.
        support = set().union(*(sets[h] for h in labels))
        return sum(vectors[root][i] for i in support)

    def ranks(image):
        # Sorted 8-bit labels encode an unordered quartet.
        a, b, c, d = sorted(image)
        return (a << 24) | (b << 16) | (c << 8) | d

    # The controls use roots zero and one. Enumerate the only earlier orbit
    # directly through the 241,920 actions when checking the second root.
    root_images = np.sort(np.stack([checker.himage(h) for h in bases[0]]).T, axis=1)
    prior = {ranks(v) for v in np.unique(root_images, axis=0).tolist()}

    def all_images(domain, base):
        actions = np.stack([checker.himage(h) for h in domain]).T
        possible = np.logical_and.reduce([np.any(actions == h, axis=1) for h in base])
        return np.unique(actions[possible], axis=0)

    cases = []
    expected = []
    counts = []

    def domain_checks(root, extras, left, secondary=None):
        base = bases[root]
        domain = tuple([*base, *extras])
        require(len(set(domain)) == len(domain), 'Repeated label')
        labels_in = set(base)
        images = all_images(domain, base)
        sec_base = set(bases[secondary]) if secondary is not None else set()
        sec_images = all_images(domain, sec_base) if secondary is not None else None
        families = []
        skipped = 0
        for chosen in combinations(range(4, len(domain)), left):
            ix = [0, 1, 2, 3, *chosen]
            family = tuple(sorted(domain[i] for i in ix))
            if root == 1 and any(ranks(q) in prior for q in combinations(family, 4)):
                skipped += 1
                continue
            normalized = [tuple(sorted(v)) for v in images[:, ix].tolist() if labels_in.issubset(v)]
            require(normalized, 'Full group omitted the identity')
            # Every full-group image carrying any quartet onto the secondary base
            # must pass. The brancher obtains the same images via its transporters.
            second = None
            if sec_images is not None:
                second = min((union_mass(secondary, tuple(sorted(v))) for v in sec_images[:, ix].tolist()
                              if sec_base.issubset(v)), default=None)
            families.append((union_mass(root, family), second, min(normalized)))
        require(families, 'Control domain contains no eligible families')
        masses = sorted(v[0] for v in families)
        mid = masses[len(masses) // 2]
        # Include the exact minimum, middle and maximum, and their strict successors.
        targets = [(t, None) for t in dict.fromkeys([-1, masses[0], mid, mid + 1, masses[-1], masses[-1] + 1])]
        if secondary is not None:
            secondary_masses = sorted(s for m, s, _ in families if s is not None and m >= mid)
            require(secondary_masses, 'Secondary screen has no marked quartet')
            boundary = secondary_masses[len(secondary_masses) // 2]
            targets += [(mid, boundary), (mid, boundary + 1), (-1, secondary_masses[-1] + 1)]

        for threshold, second_threshold in targets:
            accepted = [f for f in families if f[0] >= threshold]
            survivors = [f for f in accepted if second_threshold is None or f[1] is None or f[1] >= second_threshold]
            code = len(cases)
            cases.append([code, root, left, threshold, secondary if second_threshold is not None else -1,
                          second_threshold or 0, len(extras), *extras])
            expected.append((len(accepted), Counter(f[2] for f in survivors)))
            counts.append(dict(root=root, extra_count=left, first_threshold=threshold, secondary_threshold=second_threshold,
                               earlier_orbit_subsets=skipped, enumerated_subsets=len(families)+skipped,
                               first_pass=len(accepted), first_equal=sum(m == threshold for m, _, _ in accepted),
                               final_pass=len(survivors), secondary_equal=sum(
                                   second_threshold is not None and s == second_threshold for _, s, _ in survivors)))

    extras = (5, 6, 7, 14, 31, 52, 81, 113, 158)
    for left in (1, 2, 4, 9):
        domain_checks(0, extras, left, secondary=0 if left == 4 else None)
    domain_checks(1, (3, 5, 6, 14, 39, 67, 90, 151), 3, secondary=1)
    require(any(r['earlier_orbit_subsets'] for r in counts) and any(r['secondary_equal'] for r in counts),
            'Controls missed a pruning case')
    require(any(0 < r['final_pass'] < r['first_pass'] for r in counts)
            and any(r['final_pass'] == 0 for r in counts), 'Controls missed a reject or a mixed outcome')

    source = (HERE/'weight_search.cpp').read_text()
    marker = '\nint main(int argc, char **argv)'
    require(source.count(marker) == 1, 'Cannot isolate production entry point')
    driver = folder/'controls.cpp'
    driver.write_text(source.split(marker)[0] + '\n' + HARNESS)
    executable = folder/'controls'
    subprocess.run(['c++', '-std=c++20', '-O3', '-I', str(HERE), str(driver), '-o', str(executable)], check=True)
    requests = ''.join(' '.join(map(str, case))+'\n' for case in cases)
    output = subprocess.check_output([executable, board, weights], input=requests, text=True)
    actual, summaries = [Counter() for _ in cases], {}
    for line in output.splitlines():
        kind, i, *fields = line.split()
        i = int(i)
        require(0 <= i < len(cases), 'Unknown control case')
        data = list(map(int, fields))
        if kind == 'CASE':
            require(i not in summaries and len(data) == 2, 'Invalid control summary')
            summaries[i] = tuple(data)
        else:
            labels = tuple(data[1:])
            require(kind == 'FAMILY' and data[0] > 0 and labels not in actual[i], 'Invalid control family')
            actual[i][labels] = data[0]
    require(len(summaries) == len(expected), 'Missing control case')
    for i, (leaves, families) in enumerate(expected):
        require(actual[i] == families and summaries[i] == (leaves, sum(families.values())),
                f'Production branch search differs from exhaustive subsets in control {i}')
    return dict(production_source_sha256=sha256(source.encode()).hexdigest(),
                accepted_terminals=terminal, rejected_counterfeit_terminals=terminal,
                control_cases=len(cases), tested_sizes=sorted({4+r['extra_count'] for r in counts}),
                family_multiplicities_sha256=sha256(output.encode()).hexdigest(), cases=counts)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('matrix', type=Path)
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    with TemporaryDirectory() as temp:
        result = check(args.matrix, Path(temp))
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    else:
        require(result == json.loads((HERE/'weight-controls.json').read_bytes()), 'Control receipt differs')
    print(result['control_cases'], 'production branch controls agree with exhaustive enumeration')
