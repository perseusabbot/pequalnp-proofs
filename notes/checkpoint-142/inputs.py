"""Audit the paired and four-maximum Lean inputs against the pinned board and packets."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
C140 = HERE.parent / 'checkpoint-140'
C141 = HERE.parent / 'checkpoint-141'
sys.path.insert(0, str(C140))
from weights import Checker, FULL, PIN, positions, require


def decimal(s):
    # The wheels exceed the default Python integer-string conversion limit.
    n = 0
    for i in range(0, len(s), 9):
        digits = s[i:i + 9]
        n = n * 10**len(digits) + int(digits)
    return n


def array(source, name):
    start = re.search(r'^\s*(?:private )?def ' + name + r'\b[^\n]*? :=\s*\(?\s*#?\[', source, re.M)
    require(start is not None, f'Cannot read {name}')
    left = start.end() - 1
    depth = 1
    for match in re.finditer(r'[\[\]]', source[left + 1:]):
        depth += 1 if match[0] == '[' else -1
        if depth == 0:
            raw = source[left:left + 2 + match.start()]
            raw = raw.translate(str.maketrans({'#': '', '(': '[', ')': ']'}))
            return json.loads(raw, parse_int=decimal)
    raise ValueError(f'Unclosed array {name}')


def scalar(source, name):
    m = re.search(r'^(?:private )?def ' + name + r' : Nat := (\d+)$', source, re.M)
    require(m is not None, f'Cannot read {name}')
    return decimal(m[1])


def packet(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def packed(wheels, bits, n, checker):
    require(len(wheels) == 21 and all(0 <= w < 1 << (bits * n * 21) for w in wheels),
            'Invalid diagonal data')
    result = np.zeros((n, len(checker.cells)), dtype=np.int64)
    mask = (1 << bits) - 1
    word_mask = (1 << (bits * n)) - 1
    for p in range(21):
        for q in range(21):
            word = wheels[(q - p) % 21] >> (bits * n * p) & word_mask
            index = checker.coords.get((p, q))
            if index is None:
                require(word == 0, f'Nonzero weights outside the board at {(p, q)}')
            else:
                for i in range(n):
                    result[i, index] = word & mask
                    word >>= bits
    return result


def flags(source, bits, caps):
    flag = 1 << (bits - 1)
    require(all(0 <= c < flag for c in caps), 'Cap outside the packed range')
    require(scalar(source, 'tFlagWord') == sum(flag << (bits * i) for i in range(len(caps))),
            'Flag word differs')
    require(scalar(source, 'tFillWord') == sum((flag - 1 - c) << (bits * i) for i, c in enumerate(caps)),
            'Fill word differs')


def board_tables(source, checker):
    maxima = checker.maximum
    require([tuple(b) for b in array(source, 'ovals')] == maxima, 'Upstream oval labels differ')

    def rotate(x, s):
        return (x << s | x >> (21 - s)) & FULL

    row = [x for i in range(38) for x in array(source, f'rowMasksPart{i}')]
    col = [x for part in array(source, 'colMasks') for x in part]
    require(len(row) == len(col) == 1205, 'Upstream tile count differs')
    tiles = [[(rotate(a, s), rotate(b, s)) for s in range(21)] for a, b in zip(row, col)]
    distinct = {b for orbit in tiles for b in orbit if all(b)}
    require(distinct == set(checker.other) | set(maxima), 'Nonempty tiles differ from the reconstructed closure')

    # Reconstruct the ten coordinate maps on the 42 row and column labels.
    generators = [r + [21 + x for x in c] for r, c in zip(array(source, 'genRows'), array(source, 'genCols'), strict=True)]
    generators.append([21 + (-i) % 21 for i in range(21)] + [(-i) % 21 for i in range(21)])
    require(len(generators) == 10, 'Missing symmetry generators')
    for g in generators:
        require(sorted(g) == list(range(42)), 'Generator fails permutation check')
        for p in range(21):
            for q in range(21):
                a, b = sorted([g[p], g[21 + q]])
                require(a < 21 <= b and ((p, q) in checker.coords) == ((a, b - 21) in checker.coords),
                        'Generator changes a cell of the board')
    return tiles, generators


def move(box, action):
    word = box[0] | box[1] << 21
    transformed = sum(1 << action[i] for i in positions(word))
    return transformed & FULL, transformed >> 21


def act_word(actions, word, value):
    for i in word:
        require(type(i) is int and 0 <= i < len(actions), 'Unknown generator')
        value = actions[i][value]
    return value


def check_point_codes(source, transports):
    if 'import PairMotion' in source.splitlines():
        expected = [sum(label << (6 * i) for i, label in enumerate(action)) for action in transports]
        require(array(source, 'pointCodes') == expected, 'Packed pair point maps differ from their generator paths')
        return sum(len(action) for action in transports)
    require('private def routeTest ' in source and 'pointCodes' not in source,
            'Unrecognized direct pair-routing module')
    return 0


def check_routes(checker, source, tables, sym, tiles, generators, marks, leaf_marks, heavy, quadruples, pair_module):
    maxima = checker.maximum
    labels = {b: i for i, b in enumerate(maxima)}
    actions = [[labels[move(b, g)] for b in maxima] for g in generators]
    expected_words = [sum(label << (8 * i) for i, label in enumerate(action)) for action in actions]
    require(array(sym, 'generatorWords') == expected_words, 'Packed maximum-label actions differ')
    require(actions[:9] == array(source, 'genLabels'), 'Upstream actions differ from the coordinate maps')
    reduction = (HERE/'src/ReductionAction.lean').read_text() + (HERE/'src/ReductionSymmetry.lean').read_text()
    for text in [sym, reduction]:
        require(array(text, 'flipped') == actions[-1], 'Reflection changes the maximum labels')
        require(array(text, 'inverses') == [[a.index(i) for i in range(168)] for a in actions],
                'Wrong inverse maximum labels')

    paths = array(tables, 'paths')
    transports = [[act_word(generators, w, x) for x in range(42)] for w in paths]
    checked_point_labels = check_point_codes(pair_module, transports)
    codes = array(tables, 'routeCodes')
    require(len(codes) == 3, 'Missing pair routing table')
    observed = []
    for j, table in enumerate(codes):
        reached = set()
        require(len(table) == len(tiles), 'Missing tile code')
        for wheel, orbit in zip(table, tiles):
            require(0 <= wheel < 1 << (14 * 21), 'Invalid packed shift codes')
            for s, b in enumerate(orbit):
                code = wheel >> (14 * s) & 16383
                require(bool(code) == (b in heavy[j]), 'Wrong eligible pair mark')
                if not code:
                    continue
                path, k = divmod(code - 1, len(leaf_marks))
                require(path < len(paths) and leaf_marks[k][0] == j, 'Wrong pair route endpoint')
                g = transports[path]
                require(all(move(maxima[h], g) == maxima[h] for h in marks[j])
                        and move(b, g) == leaf_marks[k][1], 'Transport misses its marked rectangle')
                require(b not in reached, 'Heavy ordinary tile appears twice')
                reached.add(b)
        require(reached == heavy[j], 'Unrouted heavy ordinary rectangle')
        observed.append(len(reached))

    ends = array(sym, 'pairEnds')
    triples = array(sym, 'tripleMarks')
    require(ends == marks and triples == [r['maximum'] for r in packet(C141/'completed/triples.json.gz')],
            'Maximum pair or triple representatives differ')
    require(array(sym, 'quadMarks') == quadruples, 'Quadruple routing and weights disagree')

    def check_stage(table, prefix, targets):
        require(len(table) == 168, 'Missing entries in maximum-label routes')
        checked = 0
        for label, (target, word) in enumerate(table):
            require(0 <= target < len(targets) and all(0 <= g < 10 for g in word), 'Invalid maximum-label route')
            if label in prefix:
                continue
            image = sorted(act_word(actions, word, h) for h in [*prefix, label])
            require(image == targets[target], 'Maximum-label route misses its representative')
            checked += 1
        return checked

    pair_moves = array(sym, 'pairMoves')
    reduction_pair = (HERE/'src/ReductionPair.lean').read_text()
    require(array(reduction_pair, 'pairEnds') == ends and array(reduction_pair, 'pairMoves') == pair_moves,
            'Reduction and quadruple pair tables disagree')
    pair_count = check_stage(pair_moves, [0], ends)
    triple_count = sum(check_stage(t, p, triples) for t, p in zip(array(sym, 'tripleMoves'), ends, strict=True))
    quad_count = 0
    for t, p in zip(array(sym, 'fourthCodes'), triples, strict=True):
        decoded = []
        for code in t:
            value, target = divmod(code, len(quadruples))
            word = []
            while value:
                value, letter = divmod(value - 1, 10)
                word.append(letter)
            require(len(word) <= 7, 'Quadruple route exceeds the Lean decoder bound')
            decoded.append((target, word))
        quad_count += check_stage(decoded, p, quadruples)
    alternatives = array((HERE/'src/QuadSixEscape.lean').read_text(), 'alternates')
    six_count = 0
    for i, alternative in zip([159, 229], alternatives, strict=True):
        require(len(alternative) == 168, 'Missing alternative fifth labels')
        for h, (k, extra, word) in enumerate(alternative):
            if h in quadruples[i]:
                continue
            require(0 <= k < len(quadruples) and k not in (159, 229) and 0 <= extra < 168,
                    'Invalid destination for exceptional quartet')
            source_marks = [*quadruples[i], h]
            require(sorted(act_word(actions, word, x) for x in source_marks) == sorted([*quadruples[k], extra]),
                    'Exceptional quartet transport changes its five marked labels')
            six_count += 1
    counts = dict(packed_symmetry_labels=sum(len(action) for action in actions),
                  pair_heavy_routes=observed, pair_paths=len(paths), normalized_pair_extensions=pair_count,
                  normalized_triple_extensions=triple_count, normalized_quadruple_extensions=quad_count,
                  exceptional_quartet_extensions=six_count)
    if checked_point_labels:
        counts['packed_pair_point_labels'] = checked_point_labels
    return counts


def audit(matrix, pair_routes=None):
    checker = Checker(matrix)
    source = matrix.read_text()
    tiles, generators = board_tables(source, checker)
    pair = packet(HERE/'pairs.json.gz')
    earlier = packet(C140/'certificates/2.json.gz')['cases']
    roots = (HERE/'src/PairRoots.lean').read_text()
    tables = (HERE/'src/PairTables.lean').read_text()
    leaves = (HERE/'src/PairWeights.lean').read_text()
    quad = (HERE/'src/QuadWeights.lean').read_text()
    sym = (HERE/'src/QuadSymmetry.lean').read_text()
    marks = [r['maximum'] for r in pair]
    require(array(tables, 'roots') == marks[:3] and marks[-1] == [13, 14]
            and marks == [r['maximum'] for r in earlier], 'Pair roots differ')
    heavy = []
    for i, (wheel, mass) in enumerate(zip(array(roots, 'rootDiagonals'), array(roots, 'mass'), strict=True)):
        w, = packed(wheel, 24, 1, checker)
        require(np.array_equal(w, earlier[i]['proof']['w']) and sum(w) == mass, 'Packed parent certificate differs')
        a = 11 * checker.loads(w) >= mass
        reduced = np.asarray(pair[i]['w'], dtype=np.int64)
        require(np.array_equal(a, 11 * checker.loads(reduced) >= reduced.sum()), 'Reduced parent changes its marks')
        heavy.append({checker.other[k] for k in np.flatnonzero(a)})
    require(len(heavy) == 3, 'Expected three packed pair roots')

    disjoint = (C140/'src/Disjoint.lean').read_text()
    pos, double = (array(disjoint, name) for name in ('positiveRows', 'doubleRows'))
    w = np.asarray(pair[-1]['w'], dtype=np.int64)
    require(len(pos) == len(double) == 21 and all(0 <= x <= FULL for x in pos + double), 'Invalid disjoint masks')
    board = np.zeros((21, 21), dtype=np.int64)
    for i, (p, q) in enumerate(checker.cells):
        board[p, q] = w[i]
    shifted = array(disjoint, 'shiftWords')
    require(len(shifted) == 21 and all(len(r) == 21 for r in shifted), 'Missing disjoint shift word')
    for p in range(21):
        for q in range(21):
            require(board[p, q] == ((pos[p] >> q) & 1) + ((double[p] >> q) & 1), 'Disjoint weight differs')
            word = sum(int(board[(p + s) % 21, (q + s) % 21]) << (10 * s) for s in range(21))
            require(shifted[p][q] == word, 'Disjoint cyclic shifts differ')
    require(w.sum() == 312 and checker.loads(w).max() == 28, 'Disjoint root mass or cap differs')

    leaf_marks = [(i, tuple(b)) for i, r in enumerate(pair) for b, _ in r['children']]
    ls = [v for r in pair for _, v in r['children']]
    require(len(ls) == 146 and array(tables, 'masks') == [list(b) for _, b in leaf_marks], 'Pair leaf marks differ')
    require(np.array_equal(packed(array(leaves, 'leafDiagonals'), 19, 146, checker), ls), 'Packed pair leaf differs')
    caps = array(leaves, 'tLim')
    flags(leaves, 19, caps)
    for (j, b), v, cap in zip(leaf_marks, ls, caps, strict=True):
        w = np.asarray(v, dtype=np.int64)
        require(all(not w[checker.box_cells(box)].any() for box in [b, *(checker.maximum[h] for h in marks[j])]),
                'Leaf weights overlap a marked rectangle')
        require(checker.loads(w).max() == cap and w.sum() > 10 * cap, 'Pair leaf cap or margin differs')

    four_rows = packet(C141/'completed/four-weights.json.gz')
    ids = [r[0] for r in four_rows]
    require(len(ids) == 235 and array(quad, 'markedIds') == ids, 'Quadruple marks differ from C141')
    raw = gzip.decompress((HERE/'quad-six-weights.json.gz').read_bytes())
    payload = json.loads(raw)
    require([r[0] for r in payload] == ids, 'Common weight packet uses different quadruple representatives')
    values = packed(array(quad, 'wheels142'), 14, len(ids), checker)
    require(scalar(quad, 'thin') == sum(127 << (14 * k) for k in range(len(ids))) and values.max() <= 127,
            'Thin-cell masks differ')
    row_sums = []
    for p in range(21):
        cells_in_row = [i for i, (r, _) in enumerate(checker.cells) if r == p]
        totals = values[:, cells_in_row].sum(axis=1)
        require(totals.max() < 16384, 'Row sum overflows its packed digit')
        row_sums.append(sum(int(total) << (14 * k) for k, total in enumerate(totals)))
    require(array(quad, 'rowSummary') == row_sums, 'Packed row sums differ')
    caps = array(quad, 'tLim')
    flags(quad, 14, caps)
    oval_caps = array(quad, 'heavyLim')
    require(scalar(quad, 'heavyFill') == sum((8191 - c) << (14 * i) for i, c in enumerate(oval_caps)),
            'Packed maximum cap fills differ')
    hcells = np.array([checker.box_cells(box) for box in checker.maximum])
    exceptions = []
    for index, (record, w, cap, oval_cap) in enumerate(zip(payload, values, caps, oval_caps, strict=True)):
        selected, expected, ecap, hcap = record
        require(len(expected) == 336 and all(type(v) is int and 0 <= v < 16384 for v in expected)
                and np.array_equal(w, expected), 'Packed weights differ from the common four/five/six packet')
        oval_loads = w[hcells].sum(axis=1)
        require(not oval_loads[selected].any(), 'Quadruple weight overlaps a selected maximum')
        require(checker.loads(w).max() == cap == ecap and oval_loads.max() == oval_cap == hcap,
                'Quadruple cap differs')
        total = int(w.sum())
        require(max(9 * cap, 8 * cap + oval_cap) < total <= 6984, 'Packed quadruple mass differs')
        if total <= 7 * cap + 2 * oval_cap:
            exceptions.append(index)
    require(exceptions == [159, 229], 'The six-maximum exception list differs')

    route_module = (pair_routes or HERE/'src/PairRoutes.lean').read_text()
    route_counts = check_routes(checker, source, tables, sym, tiles, generators, marks, leaf_marks, heavy, ids, route_module)
    n = len(pair) + len(ls) + len(ids)
    return dict(upstream_matrix_sha256=PIN, nonempty_maximal_rectangles=len(checker.other) + len(checker.maximum),
                legal_cells=len(checker.cells), illegal_cells=441 - len(checker.cells),
                pair_root_columns=len(pair), pair_leaf_columns=len(ls), quad_columns=len(ids),
                quad_packet_sha256=sha256(raw).hexdigest(), quad_row_summary_digits=21 * len(ids),
                six_ordinary_cap_exceptions=exceptions,
                compared_cell_weights=441 * n, checked_illegal_cell_weights=(441 - len(checker.cells)) * n,
                disjoint_shift_digits=441 * 21, **route_counts)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('matrix', type=Path)
    ap.add_argument('--pair-routes', type=Path, help='audit an alternate pair-routing module')
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    result = audit(args.matrix, args.pair_routes)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    elif args.pair_routes is None:
        require(result == json.loads((HERE/'inputs.json').read_bytes()), 'Input audit receipt differs')
    print(result['compared_cell_weights'], 'cell weights and', sum(result['pair_heavy_routes']), 'pair routes checked')
