"""Check the row-completing triple orbit against the size-fourteen search journal."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess

from catalog import ALL, N, ROWS, catalog

HERE = Path(__file__).resolve().parent
ZERO = tuple(ALL ^ a for a in ROWS)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def orbit(seed, generators):
    seen = {seed}
    queue = [seed]
    for x in queue:
        for move in generators:
            y = move(x)
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def positions(a):
    return [i for i in range(a.bit_length()) if a >> i & 1]


def symmetry(g):
    check(sorted(g) == list(range(42)), 'nonpermutation')
    for r in range(N):
        for c in range(N):
            a, b = sorted((g[r], g[c+N]))
            check(a < N <= b and ((ROWS[a] >> (b-N)) ^ (ROWS[r] >> c)) & 1 == 0, 'matrix symmetry failed')
    def move(box):
        mask = sum(1 << g[i] for i in positions(box[0] | box[1] << N))
        return mask & ALL, mask >> N
    return move


def whole_row_triples(maxima, transpose):
    boxes = [(b, a) if transpose else (a, b) for a, b in maxima]
    domains = ([sum((m >> c & 1) << i for i, m in enumerate(ZERO)) for c in range(N)]
               if transpose else ZERO)
    hit = Counter()
    for i, domain in enumerate(domains):
        local = [t for t, (rows, _) in enumerate(boxes) if rows >> i & 1]
        for a, b, c in combinations(local, 3):
            if boxes[a][1] | boxes[b][1] | boxes[c][1] == domain:
                hit[a,b,c] += 1
    return hit


def support(box, indices):
    return sum(1 << indices[i,j] for i in positions(box[0]) for j in positions(box[1]))


def dual_check(w, e, before, root, masks, loads):
    after = before & ~masks[e]
    cap = loads[e]
    need = root.bit_count() - cap
    weight = root & after
    pool = [(s, (s & weight).bit_count(), (s & after).bit_count()) for j,s in enumerate(masks)
            if j != e and loads[j] <= cap and (s & weight).bit_count() + 9*cap >= need and s & after]
    while pool:
        best_weight = max(x[1] for x in pool)
        best_area = max(x[2] for x in pool)
        new = [x for x in pool if x[1] + 9*best_weight >= need and x[2] + 9*best_area >= after.bit_count()]
        if len(new) == len(pool):
            break
        pool = new
    check(len(w) == 336 and all(type(v) is int and v >= 0 and (v == 0 or after >> i & 1)
                                 for i,v in enumerate(w)), 'bad dual support')
    peak = max((sum(w[i] for i in positions(s)) for s,_,_ in pool), default=0)
    check(sum(w) > 10*peak, 'dual did not exclude all surviving companions')
    return dict(weight=sum(w), capacity=peak, margin=sum(w)-10*peak, candidates=len(pool))


def inspect(notes):
    maximal = catalog()
    maximum = sorted(box for box in maximal if box[0].bit_count()*box[1].bit_count() == 36)
    ordinary = sorted(maximal-set(maximum))
    check((len(maximum),len(ordinary)) == (168,25067), 'catalog mismatch')
    cells = [(r,c) for r in range(N) for c in positions(ZERO[r])]
    indices = {p:j for j,p in enumerate(cells)}
    source = json.loads(gzip.decompress((notes/'checkpoint-142/completed14/three-weights.json.gz').read_bytes()))
    ids, w = source[19]
    ids = tuple(ids)
    check(ids == (35,39,57) and len(w) == 336 and set(w) == {0,47619}, 'unexpected root')
    root = sum(1 << j for j,t in enumerate(w) if t)
    before = (1 << 336) - 1
    for j in ids:
        before &= ~support(maximum[j],indices)
    check(root & ~before == 0 and root.bit_count() == 210, 'root mass')
    full, stab = [list(map(symmetry, family)) for family in json.loads((HERE/'orbit19-generators.json').read_text())]
    lookup = {b:i for i,b in enumerate(maximum)}
    def triple_action(move):
        p = [lookup[move(box)] for box in maximum]
        return lambda t: tuple(sorted(p[i] for i in t))
    physical = orbit(ids, list(map(triple_action, full)))
    rows, columns = whole_row_triples(maximum,False), whole_row_triples(maximum,True)
    check(set(rows)==set(columns)==physical and len(physical)==2016 and
          set(rows.values())==set(columns.values())=={1}, 'row and column triples differ')
    check(all(triple_action(g)(ids)==ids for g in stab),'triple stabilizer failed')
    weighted_cells = {cells[i] for i in positions(root)}
    for g in stab:
        check(all((g((1<<r,1<<c))[0].bit_length()-1,g((1<<r,1<<c))[1].bit_length()-1)
                  in weighted_cells for r,c in weighted_cells), 'root weight not invariant')
    masks = [support(box,indices) for box in ordinary]
    loads = [(s & root).bit_count() for s in masks]
    eligible = {i for i,v in enumerate(loads) if 11*v >= root.bit_count()}
    index = {b:i for i,b in enumerate(ordinary)}
    records = {}
    for line in (notes/'checkpoint-143/three.tsv').read_text().splitlines():
        kind, orbit_id, mark, *counts = line.split()
        if orbit_id != '19':
            continue
        e = int(mark)
        check(kind=='EXCLUDED' and e not in records and len(counts)==7,'malformed or duplicate record')
        records[e] = tuple(map(int,counts))
    left = set(eligible)
    marks = {}
    while left:
        e = min(left)
        part = {index[x] for x in orbit(ordinary[e],stab)}
        check(part <= left and all(loads[x]==loads[e] for x in part), 'invalid mark orbit')
        left -= part
        marks[e] = [len(part), loads[e]]
    check(marks.keys()==records.keys() and len(records)==17 and len(eligible)==1860, 'mark coverage')
    for e,(mass,load,pool,nodes,term,empty,branches) in records.items():
        remaining = root & ~masks[e]
        floor = root.bit_count() - 10*load
        expected_pool = sum(j!=e and v<=load and (masks[j] & remaining).bit_count() >= floor
                            for j,v in enumerate(loads))
        check(marks[e]==[mass,load] and pool==expected_pool and
              nodes>0 and term+empty+branches<=nodes, 'journal vs independently reconstructed mark')
    packet = json.loads(gzip.decompress((notes/'checkpoint-142/completed14/three-dual.json.gz').read_bytes()))
    duals = {e:dual_check(w,e,before,root,masks,loads) for i,e,w in packet if i==19}
    check(set(duals)=={1236,1793}, 'wrong dual set')
    holes = [sum(1<<c for c in positions(ZERO[r]) if before>>indices[r,c]&1) for r in range(N)]
    report = dict(representative=ids, row_and_column_triples=len(physical), uncovered=before.bit_count(),
                  root_mass=root.bit_count(), eligible_marks=len(eligible), marks=marks, duals=duals,
                  all_recorded_tree_nodes=sum(x[3] for x in records.values()))
    return report, holes, [int(bool(t)) for t in w], records


def replay(notes, holes, weights, records, jobs):
    with TemporaryDirectory() as tmp:
        folder=Path(tmp)
        board=folder/'board'
        board.write_text(' '.join(map(str,ZERO))+'\n')
        engine=folder/'frontier'
        subprocess.run(['c++','-O3','-std=c++20','-Wno-return-type',
                        notes/'checkpoint-142/frontier.cpp','-o',engine],check=True)
        def search(e):
            data=' '.join(map(str,[11,*holes,*weights]))+'\n'+str(e)+'\n'
            line=subprocess.check_output([engine,board],input=data,text=True).split()
            check(line==['EXCLUDED',str(e),*map(str,records[e][1:])], f'tree replay for mark {e}')
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(search, sorted(records,key=lambda e:-records[e][3])))


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--notes',type=Path,default=HERE.parent)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--replay-trees',action='store_true',help='repeat all 17 inherited C++ decisions')
    group.add_argument('--fast-trees',action='store_true',help='replay the eleven decisions with root load 20')
    parser.add_argument('--jobs',type=int,default=1)
    args=parser.parse_args()
    report,holes,weights,records=inspect(args.notes)
    selected=records if args.replay_trees else {e:v for e,v in records.items() if args.fast_trees and v[1]==20}
    if selected:
        replay(args.notes,holes,weights,selected,args.jobs)
    report['trees_replayed']=sorted(selected)
    report['replayed_nodes']=sum(v[3] for v in selected.values())
    print(json.dumps(report,indent=2))
