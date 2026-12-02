"""Reconstruct the four remaining maximum budgets from integer weights on the posted matrix."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / 'checkpoint-145'
sys.path.insert(0, str(PREVIOUS))
import nine
from nine import seven, require

COUNTS = (10, 11, 12, 13)
BANK_LIMIT = 160


def inputs(matrix):
    board = seven.Checker(matrix)
    quartets = [row[0] for row in json.loads(gzip.decompress(
        (HERE.parent / 'checkpoint-142/quad-six-weights.json.gz').read_bytes()))]
    moves = json.loads(gzip.decompress((PREVIOUS / 'quartet-moves.json.gz').read_bytes()))
    codes = nine.transport(moves, nine.symmetries(board, matrix), quartets)
    older = json.loads((PREVIOUS / 'higher.json').read_bytes())['cases']
    require([r['maximum_count'] for r in older] == list(COUNTS), 'Missing earlier budget')
    return board, quartets, codes, {r['maximum_count']: r['surviving_indices'] for r in older}


def unpack(packet, expected):
    require([row['quartet'] for row in packet] == expected, 'Starting quartets differ from the earlier frontier')
    records, parent_ids, routes = [], [0]*235, [[0]*168 for _ in range(235)]
    for row in packet:
        k = row['quartet']
        parent_ids[k] = len(records)
        records.append(dict(quartet=k, weights=row['parent']))
        for child in row['children']:
            index = len(records)
            records.append(dict(quartet=k, weights=child['weights']))
            marks = child['marks']
            require(marks and sorted(set(marks)) == marks, 'Empty or repeated child pivot')
            for h in marks:
                require(type(h) is int and 0 <= h < 168 and routes[k][h] == 0, 'Duplicate child assignment')
                routes[k][h] = index+1
    return records, parent_ids, routes


def check_child(k, h, q, b, code, data, parent, load, permitted):
    child = code-1
    require(data['records'][child]['quartet'] == k, 'Child belongs to another quartet')
    w, c = data['masses'][parent], data['caps'][parent]
    other = data['maximum'][child]
    low = max(0, w-b*c-(q-1)*load[h])
    room = data['masses'][child]-b*data['caps'][child]-other[h]
    partner_cap = max((other[x] for x in permitted if x != h and low <= load[x] <= load[h]), default=0)
    margin = room-(q-1)*partner_cap
    require(low <= 2**31 and (room-1)//(q-1) < 2**31 and margin > 0, 'Child fails the strict weight bound')
    return margin


def verify(n, starts, data, parent_ids, routes, codes):
    q, b = n-4, 13-n
    direct, children = [], []
    blocked = 0
    for k in starts:
        parent = parent_ids[k]
        require(data['records'][parent]['quartet'] == k, 'Parent belongs to another quartet')
        w, cap, load = data['masses'][parent], data['caps'][parent], data['maximum'][parent]
        require(w > b*cap, 'Parent cannot exclude the empty set of maxima')
        permitted = [h for h in range(168) if not codes[k][h]]
        for h in range(168):
            route = routes[k][h]
            if codes[k][h]:
                require(route == 0, 'A child was assigned to an excluded label')
                blocked += 1
            elif not route:
                margin = w-b*cap-q*load[h]
                require(margin > 0, 'Direct pivot fails the strict weight bound')
                direct.append(margin)
            else:
                require(w <= b*cap+q*load[h], 'Unnecessary child assignment')
                children.append(check_child(k,h,q,b,route,data,parent,load,permitted))
    require(len(direct)+len(children)+blocked == 168*len(starts), 'Incomplete pivot inventory')
    return dict(maxima=n, exceptional_budget=b, starting_quartets=len(starts), inherited_exclusions=235-len(starts),
                parent_weights=len(starts), child_weights=len(data['records'])-len(starts),
                root_label_pairs=168*len(starts), descending_symmetries=blocked, direct_pivots=len(direct),
                child_pivots=len(children), quartets_requiring_children=sum(any(routes[k]) for k in starts),
                minimum_direct_margin=min(direct), minimum_child_margin=min(children),
                exceptional_capacity_checks=25067*len(data['records']))


def controls(n, starts, data, parent_ids, routes, codes):
    q, b = n-4, 13-n
    k, h = next((k,h) for k in starts for h in range(168) if routes[k][h])
    child = routes[k][h]-1
    p = parent_ids[k]
    permitted = [x for x in range(168) if not codes[k][x]]
    load, other = data['maximum'][p], data['maximum'][child]
    low = max(0, data['masses'][p]-b*data['caps'][p]-(q-1)*load[h])
    cap = max((other[x] for x in permitted if x != h and low <= load[x] <= load[h]), default=0)
    damaged = dict(data, masses=data['masses'].copy())
    damaged['masses'][child] = b*data['caps'][child]+other[h]+(q-1)*cap
    missing = [row.copy() for row in routes]
    missing[k][h] = 0
    trials = [('missing child', lambda: verify(n, starts, data, parent_ids, missing, codes), 'Direct pivot'),
              ('child equality', lambda: check_child(k,h,q,b,child+1,damaged,p,load,permitted), 'strict weight bound')]
    for name, action, message in trials:
        try:
            action()
        except ValueError as error:
            require(message in str(error), 'Unexpected error in '+name)
        else:
            raise ValueError('Invalid control accepted: '+name)
    return [name for name, _, _ in trials]


def bank_source(name, data, board):
    source = nine.weight_source(name, data, board)
    previous = 'Checkpoint145.'+name
    current = 'Checkpoint146.'+name
    return source.replace(previous, current).replace('Generated by nine.py', 'Generated by partners.py')


def budget_source(n, shards, parent_ids, routes):
    parent_width = max(parent_ids).bit_length()
    child_width = max(max(row) for row in routes).bit_length()
    rows = seven.array(hex(seven.pack(row,child_width)) for row in routes)
    names = [name for name, _ in shards]
    segments = []
    for name, size in shards:
        segments.extend([f'private def from{name} (i : Nat) : Weight :=',f'  let j := Fin.ofNat {size} i',
                         f'  ⟨{name}.owner j,{name}.measure j,{name}.row j,{name}.rowCorrect j,{name}.loadSmall j⟩',''])
    start = 0
    branches = []
    for j,(name,size) in enumerate(shards):
        index = 'i' if start == 0 else f'(i-{start})'
        selected = f'from{name} {index}'
        branches.append('  '+(selected if j+1==len(shards) else f'if i < {start+size} then {selected} else'))
        start += size
    header = ['import PartnerBudget', *['import '+name for name in names], '', f'namespace Checkpoint146.Count{n}',
              'open PEqualNP.Outside.L_meta_9338', '', *segments, 'private def weight (i : Nat) : Weight :=',
              *branches, '', f'private def parentIds := {hex(seven.pack(parent_ids,parent_width))}',
              'private def parent (k : Fin 235) := weight ((parentIds >>> ('+str(parent_width)+'*k.val)) % 2^'+str(parent_width)+')',
              f'private def routes : Array Nat := {rows}',
              'private def child (k : Fin 235) (h : H) : Option Weight :=',
              f'  let id := (routes[k.val]! >>> ({child_width}*h.val)) % 2^{child_width}',
              '  if id = 0 then none else some (weight (id-1))','',
              'private def check (i : Nat) :=', '  let k := Fin.ofNat 235 i',
              f'  test {n-10} k (parent k) (child k)', '', seven.slices('allRows','check',235,3),'',
              f'theorem impossible : Impossible {n-10} := by',f'  apply excludeCount {n-10} parent child',
              '  intro k','  simpa only [check,Fin.ofNat_val_eq_self] using allRows k.val (by omega) k.isLt','',
              '#print axioms impossible',f'end Checkpoint146.Count{n}','']
    return '\n'.join(header)


def computed(matrix):
    board, quartets, codes, previous = inputs(matrix)
    require(len(board.other) == 25067 and len(board.maximum) == 168 and len(quartets) == 235, 'Board inventory differs')
    files, summaries = {}, []
    for n in COUNTS:
        packet = json.loads(gzip.decompress((HERE / f'weights-{n}.json.gz').read_bytes()))
        starts = previous[n]
        records, parent_ids, routes = unpack(packet, starts)
        data = seven.summarize(records, board, quartets)
        summary = verify(n, starts, data, parent_ids, routes, codes)
        summary['rejected_controls'] = controls(n, starts, data, parent_ids, routes, codes)
        summaries.append(summary)
        num_shards = (len(records)+BANK_LIMIT-1)//BANK_LIMIT
        width = (len(records)+num_shards-1)//num_shards
        shards = []
        for start in range(0, len(records), width):
            name = f'Weights{n}{chr(65+len(shards))}'
            block = {key: values[start:start+width] for key,values in data.items()}
            shards.append((name,len(block['records'])))
            files[name+'.lean'] = bank_source(name, block, board)
        files[f'Count{n}.lean'] = budget_source(n, shards, parent_ids, routes)
    return files, dict(matrix_sha256=seven.PIN, budgets=summaries, generated_source_sha256={
        name: sha256(source.encode()).hexdigest() for name, source in files.items()})


def generate(matrix, destination=None):
    files, summary = computed(matrix)
    require(summary == json.loads((HERE / 'partners.json').read_bytes()), 'Counts or generated sources differ')
    if destination is not None:
        destination.mkdir(parents=True,exist_ok=True)
        for name, source in files.items():
            (destination/name).write_text(source)
    return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('--generate', type=Path)
    args = parser.parse_args()
    for row in generate(args.matrix,args.generate)['budgets']:
        print(f"{row['maxima']} maxima, {row['starting_quartets']} quartets, "
              f"{row['child_pivots']} second-weight pivots, all excluded")
