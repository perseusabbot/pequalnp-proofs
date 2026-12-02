"""Verify the size-seven integer certificates on the pinned board and reproduce their Lean inputs."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / 'checkpoint-142'
sys.path.insert(0, str(HERE.parent / 'checkpoint-140'))
from weights import Checker, PIN, require


def array(values):
    return '#[' + ','.join(map(str, values)) + ']'


def pack(values, width):
    return sum(int(x) << (width*i) for i, x in enumerate(values))


def merge_slices(names):
    if len(names) == 1:
        return names[0]
    middle = len(names) // 2
    return f'(combine {merge_slices(names[:middle])} {merge_slices(names[middle:])})'


def slices(name, test, count, step):
    pieces = []
    names = []
    for start in range(0, count, step):
        end = min(count, start + step)
        label = f'{name}At{start}'
        pieces.append(f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 20000 in\n'
                      f'private theorem {label} : ValidOn {test} {start} {end} :=\n'
                      f'  scanned _ {start} {end-start} (by decide +kernel)')
        names.append(label)
    pieces.append(f'private theorem {name} : ValidOn {test} 0 {count} := {merge_slices(names)}')
    return '\n\n'.join(pieces)


def summarize(records, checker, quartets):
    matrix = []
    caps = []
    masses = []
    maximum = []
    box_indices = np.array([checker.box_cells(box) for box in checker.maximum])
    for record in records:
        root = record['quartet']
        weights = record['weights']
        require(type(root) is int and 0 <= root < 235, 'Invalid quartet index')
        require(len(weights) == 336 and all(type(w) is int and 0 <= w <= 1_000_000 for w in weights),
                'Weights must be bounded nonnegative integers on every zero cell')
        row = np.array(weights, dtype=np.int64)
        loads = row[box_indices].sum(axis=1)
        require(all(loads[h] == 0 for h in quartets[root]), 'Weight on a fixed maximum')
        matrix.append(weights)
        caps.append(int(checker.loads(row).max()))
        masses.append(sum(weights))
        maximum.append(loads.tolist())
    return dict(records=records, weights=matrix, caps=caps, masses=masses, maximum=maximum)


def check_routes(parents, children):
    require([r['quartet'] for r in parents['records']] == list(range(235)), 'Missing quartet')
    routes = [[-1]*168 for _ in range(235)]
    for i, r in enumerate(children['records']):
        k = r['quartet']
        require(r['marks'] and r['marks'] == sorted(set(r['marks'])), 'Invalid marked list')
        for h in r['marks']:
            require(type(h) is int and 0 <= h < 168 and routes[k][h] == -1, 'Duplicate or invalid mark')
            routes[k][h] = i
    parent_gaps = []
    child_gaps = []
    direct = 0
    physical_marks = 0
    for k, group in enumerate(routes):
        marks = 0
        for h, index in enumerate(group):
            first = parents['masses'][k] - 6*parents['caps'][k] - 3*parents['maximum'][k][h]
            if index == -1:
                require(first > 0, f'Missing a child at quartet {k}, label {h}')
                parent_gaps.append(first)
                continue
            require(first <= 0, 'Redundant child assignment')
            loads = children['maximum'][index]
            second = children['masses'][index] - 6*children['caps'][index] - loads[h] - 2*max(loads)
            require(second > 0, f'Child inequality fails at quartet {k}, label {h}')
            child_gaps.append(second)
            marks += 1
        direct += marks == 0
        physical_marks += marks
    return routes, dict(quartets=235, direct_quartets=direct, split_quartets=235-direct,
                        label_checks=235*168, heavy_labels=physical_marks,
                        child_weights=len(children['records']), smallest_direct_margin=min(parent_gaps),
                        smallest_child_margin=min(child_gaps))


def rejection_controls(parents, children, routes):
    # Set each side exactly at the boundary while keeping every other margin nonnegative.
    root = next(k for k, row in enumerate(routes) if all(i == -1 for i in row))
    parent_tie = dict(parents, masses=parents['masses'].copy())
    parent_tie['masses'][root] = 6*parents['caps'][root]+3*max(parents['maximum'][root])
    child_tie = dict(children, masses=children['masses'].copy())
    marks = children['records'][0]['marks']
    loads = children['maximum'][0]
    child_tie['masses'][0] = 6*children['caps'][0]+2*max(loads)+max(loads[h] for h in marks)
    omitted = dict(children, records=children['records'].copy())
    omitted['records'][0] = dict(omitted['records'][0],marks=marks[1:]) if len(marks)>1 else dict(
        omitted['records'][0],marks=[])
    trials = [('parent equality',parent_tie,children,'Missing a child'),
              ('child equality',parents,child_tie,'Child inequality fails'),
              ('missing mark',parents,omitted,'Missing a child' if len(marks)>1 else 'Invalid marked list')]
    for label, primary, secondary, expected in trials:
        try:
            check_routes(primary, secondary)
        except ValueError as error:
            require(expected in str(error), 'Unexpected rejection in ' + label)
        else:
            raise ValueError('Accepted invalid control: ' + label)
    return [label for label,*_ in trials]


def bank_source(name, data, checker):
    # Specialize the previous kernel-checked bit-packing proof to the new digits and weights.
    old = (PRIOR/'src/QuadWeights.lean').read_text()
    core = old[old.index('abbrev tK') : old.index('def heavyLim')]
    rows = data['weights']
    count = len(rows)
    largest = max(data['masses'])
    thin = (1 << max(map(max, rows)).bit_length()) - 1
    bits = max(largest.bit_length()+1, (21*thin).bit_length()+1)
    width = count * bits
    flag = 1 << (bits-1)
    words = {c: pack((w[i] for w in rows), bits) for i, c in enumerate(checker.cells)}
    diagonals = [pack((words.get((p, (p+q)%21), 0) for p in range(21)), width) for q in range(21)]
    summaries = [sum(words.get((p,q),0) for q in range(21)) for p in range(21)]
    def const(field, value):
        nonlocal core
        core, n = re.subn(rf'^(?:private )?def {field}\b.*$', '@@'+field+'@@', core, flags=re.M)
        require(n == 1, 'Missing template field ' + field)
        fields['@@'+field+'@@'] = value
    fields = {}
    const('wheels142', 'def diagonals : Array Nat := '+array(map(hex, diagonals)))
    const('tLim','def tLim (k : tK) : Nat := ('+array(data['caps'])+' : Array Nat)[k.val]!')
    const('tFillWord','def tFillWord : Nat := '+hex(pack((flag-1-c for c in data['caps']), bits)))
    const('tFlagWord','def tFlagWord : Nat := '+hex(pack([flag]*count, bits)))
    const('thin','private def thin : Nat := '+hex(pack([thin]*count, bits)))
    const('rowSummary','private def rowSummary (p : V) : Nat := ('+
          array(map(hex,summaries))+' : Array Nat)[p.val]!')
    numerals = {14: bits, 13: bits-1, 235: count, 3290: width, 69090: 21*width, 16384: 2**bits,
                8192: flag, 8191: flag-1, 127: thin, 2667: 21*thin, 6984: largest}
    core = re.sub(r'\b[0-9]+\b', lambda m: str(numerals.get(int(m[0]),int(m[0]))), core)
    core = core.replace('wheels142', 'diagonals')
    core = core.replace('set_option exponentiation.threshold 3000 in',
                        f'set_option exponentiation.threshold {max(3000,width)} in')
    for key, value in fields.items():
        core = core.replace(key.replace('wheels142','diagonals'), value)
    total_words = [pack(loads,bits) for loads in zip(*data['maximum'])]
    owner = ('k' if name=='Parent' else
             '(' + array([r['quartet'] for r in data['records']]) + ' : Array (Fin 235))[k.val]!')
    table = f'def owner (k : tK) : Fin 235 := {owner}\n'
    table += 'def top (k : tK) : Nat := ('+array(map(max,data['maximum']))+' : Array Nat)[k.val]!\n'
    table += 'def boardWord : Nat := '+hex(pack(data['masses'],bits))+'\n'
    table += 'def ovalWords : Array Nat := '+array(map(hex,total_words))+'\n'
    tail = (HERE/'src/SevenBank.lean.in').read_text().replace('__COUNT__',str(count))
    tail = tail.replace('__CAP_SLICES__',slices('capSlices','capTest',count,8))
    namespace = 'Checkpoint143.' + name
    return ('import QuadWeights\nimport SevenRule\n\n/- Generated by seven.py from the certified integer weights. -/\n'
            f'namespace {namespace}\nopen Finset PEqualNP.Outside.L_meta_9338\n'
            + core + table + tail + f'end {namespace}\n')


def route_source(routes):
    # Zero selects the parent. A child code is its one-based index in a 168-digit row.
    width = max(i+1 for row in routes for i in row).bit_length()
    words = [pack((i+1 for i in row), width) for row in routes]
    s = (HERE/'src/SevenRoutes.lean.in').read_text()
    return s.replace('__ROUTE_WORDS__', array(map(hex,words))).replace('__BITS__', str(width)).replace(
        '__ROUTE_SLICES__',slices('allRoutes','routeTest',235,4))


def computed(matrix):
    checker = Checker(matrix)
    inherited = json.loads(gzip.decompress((PRIOR/'quad-six-weights.json.gz').read_bytes()))
    quartets = [r[0] for r in inherited]
    packet = json.loads(gzip.decompress((HERE/'seven-weights.json.gz').read_bytes()))
    parent = summarize(packet['parents'], checker, quartets)
    child = summarize(packet['children'], checker, quartets)
    routes, stats = check_routes(parent, child)
    stats['rejected_controls'] = rejection_controls(parent, child, routes)
    files = {'SevenParent.lean': bank_source('Parent',parent,checker),
             'SevenChild.lean': bank_source('Child',child,checker),
             'SevenRoutes.lean': route_source(routes)}
    stats.update(pinned_matrix_sha256=PIN, exceptional_rectangles=len(checker.other),
                 maximum_rectangles=len(checker.maximum), parent_weights=len(parent['records']),
                 cell_entries=441*(len(parent['records'])+len(child['records'])),
                 formal_source_sha256={n:sha256(v.encode()).hexdigest() for n,v in files.items()})
    return files, stats


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('--write', action='store_true', help='Regenerate the three Lean files and certificate receipt')
    args = parser.parse_args()
    files, stats = computed(args.matrix)
    outputs = {HERE/'src'/n:v for n,v in files.items()}
    outputs[HERE/'seven.json'] = json.dumps(stats,indent=2)+'\n'
    for path, text in outputs.items():
        if args.write:
            path.write_text(text)
        else:
            require(path.read_text() == text, 'Reproduction differs from ' + path.name)
    print(f"{stats['quartets']} quartets, {stats['heavy_labels']} marked cases, {stats['child_weights']} child weights verified")
