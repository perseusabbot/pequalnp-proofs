"""Rebuild, resume or audit the three-maximum size-14 search."""
import argparse
from contextlib import contextmanager
import fcntl
import gzip
from hashlib import sha256
import json
from math import comb, gcd
from functools import reduce
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'checkpoint-140'))
from input_data import ROWS, group, require
from rectangles import bits, covered_rows, maximal_rectangles, six_rectangles


class Board:
    def __init__(self, folder):
        self.path = folder/'board'
        self.path.write_text(' '.join(map(str,ROWS))+'\n')
        self.maximum = six_rectangles()
        self.other = sorted(maximal_rectangles() - set(self.maximum))
        require(len(self.maximum)==168 and len(self.other)==25067,'Unexpected inventory')
        self.index = {a | (b<<21): j for j,(a,b) in enumerate(self.other)}
        self.cells = [(r,c) for r,mask in enumerate(ROWS) for c in bits(mask)]
        self.cell_ids = {cell:i for i,cell in enumerate(self.cells)}
        self.postings = np.full((len(self.other),28),336,dtype=np.int32)
        for j,(a,b) in enumerate(self.other):
            ids = [self.cell_ids[r,c] for r in bits(a) for c in bits(b)]
            self.postings[j,:len(ids)] = ids
        self.group = group()
        self.actions = np.frombuffer(b''.join(self.group),dtype=np.uint8).reshape(-1,42)
        self.images = {}
        self.weights = json.loads(gzip.decompress((HERE/'completed14/three-weights.json.gz').read_bytes()))
        # Rank the sorted images (a,b,c) by a + C(b,2) + C(c,3), then check
        # that the twenty families partition all C(168,3) possible triples.
        words=np.array([a | (b<<21) for a,b in self.maximum],dtype=np.uint64)
        order=np.argsort(words)
        sorted_words=words[order]
        indices={}
        self.seeds=[]
        seen=np.zeros(comb(168,3),dtype=bool)
        require(len(self.weights)==20,'Wrong number of roots')
        for ids,_ in self.weights:
            require(len(ids)==3 and ids==sorted(set(ids)) and all(type(j) is int and 0<=j<168 for j in ids),
                    'Invalid maximum triple')
            for j in ids:
                if j not in indices:
                    image=self.image(int(words[j]))
                    pos=np.searchsorted(sorted_words,image)
                    require(np.all(pos<168) and np.array_equal(sorted_words[pos],image),'Maximum image missing')
                    indices[j]=order[pos]
            a,b,c=np.sort(np.stack([indices[j] for j in ids]),axis=0)
            ranks=np.unique(a+b*(b-1)//2+c*(c-1)*(c-2)//6)
            require(not np.any(seen[ranks]),'Maximum triple orbits overlap')
            seen[ranks]=True
            self.seeds.append([*ids,len(ranks)])
        require(np.all(seen),'Missing maximum triples')

    def image(self, word):
        if word not in self.images:
            image=np.zeros(len(self.group),dtype=np.uint64)
            for i in bits(word):
                image |= np.left_shift(np.uint64(1),self.actions[:,i].astype(np.uint64))
            self.images[word]=image
        return self.images[word]

    def stabilizer(self, ids, mass):
        words = [a | (b<<21) for a,b in (self.maximum[i] for i in ids)]
        fixed = np.ones(len(self.group),dtype=bool)
        for word in words:
            fixed &= np.isin(self.image(word),words)
        sym = [self.group[i] for i in np.flatnonzero(fixed)]
        require(len(sym)*mass==len(self.group),'Wrong setwise stabilizer order')
        return sym

    def root(self, i):
        ids,mass = self.seeds[i][:-1],self.seeds[i][-1]
        saved,raw = self.weights[i]
        require(ids==saved and len(raw)==336 and all(type(x) is int and 0<=x<=1000000 for x in raw),
                'Malformed root weight')
        fixed = [self.maximum[j] for j in ids]
        masks = [r & ~s for r,s in zip(ROWS,covered_rows(fixed))]
        sym = self.stabilizer(ids,mass)
        # Average on each cell orbit. Integer rounding preserves symmetry.
        w = [0]*336
        left = set(range(336))
        while left:
            r,c = self.cells[min(left)]
            orb = set()
            for g in sym:
                a,b = sorted((g[r],g[c+21]))
                orb.add(self.cell_ids[a,b-21])
            require(min(left) in orb and orb<=left,'Invalid cell orbit')
            val = sum(raw[u] for u in orb)//len(orb)
            for u in orb: w[u] = val
            left -= orb
        scale = reduce(gcd,w)
        require(scale>0,'Zero weight vector')
        w = [v//scale for v in w]
        require(all(not v or masks[r]>>c&1 for v,(r,c) in zip(w,self.cells)),'Covered cell is weighted')
        loads = np.array([*w,0],dtype=np.int64)[self.postings].sum(axis=1)
        heavy = set(map(int,np.flatnonzero(11*loads>=sum(w))))
        marks = {}
        while heavy:
            e = min(heavy)
            a,b = self.other[e]
            labels = list(bits(a | (b<<21)))
            orb = {self.index[sum(1<<g[x] for x in labels)] for g in sym}
            require(e in orb and orb<=heavy and all(loads[x]==loads[e] for x in orb),'Invalid marked orbit')
            marks[e] = (len(orb),int(loads[e]))
            heavy -= orb
        return masks,w,marks


@contextmanager
def solver(binary,board,slots,masks,w):
    with subprocess.Popen([binary,board],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
        try:
            print(*[slots,*masks,*w],file=proc.stdin,flush=True)
            def run(mark):
                print(mark,file=proc.stdin,flush=True)
                line = proc.stdout.readline()
                require(line.endswith('\n'),'Solver ended before decision')
                return line.strip().split()
            yield run
        finally:
            proc.stdin.close()
            require(proc.wait()==0,'Solver failed')


def parsed(line):
    kind,*nums = line.split()
    require(kind=='EXCLUDED' and len(nums)==9,'Malformed child decision')
    i,e,mass,load,pool,nodes,terminal,empty,branches = map(int,nums)
    require(0<=i<20 and 0<=e<25067 and mass>0 and load>0 and 0<=pool<25067 and
            nodes>=1 and min(terminal,empty,branches)>=0 and terminal+empty+branches<=nodes,'Invalid counters')
    return i,e,mass,load,pool,nodes


def receipts(path):
    result = {}
    if path.is_file():
        for line in path.read_text().splitlines():
            key = parsed(line)[:2]
            require(key not in result,'Repeated child decision')
            result[key] = line
    return result


def controls(board,binary):
    # With one marked rectangle, the remaining pair of incompatible cells requires two slots.
    incompatible = [(0,1),(1,2),(2,12)]
    pick = next(j for j,(a,b) in enumerate(board.other)
                if a>>0&1 and b>>1&1 and all(not(a>>r&1 and b>>c&1) for r,c in incompatible[1:]))
    for length,slots,yes in [(1,1,True),(3,2,False),(3,3,True)]:
        masks = [0]*21
        for r,c in incompatible[:length]: masks[r] |= 1<<c
        w = [int((r,c) in incompatible[:length]) for r,c in board.cells]
        if length>slots:
            w = [int((r,c)==incompatible[0]) for r,c in board.cells]
        with solver(binary,board.path,slots,masks,w) as run:
            row=run(pick)
        require(row[0]==('COVER' if yes else 'EXCLUDED') and int(row[1])==pick,'Child control failed')
        if yes:
            axes=list(map(int,row[8:]))
            boxes=[board.other[pick],*zip(axes[::2],axes[1::2],strict=True)]
            hit=covered_rows(boxes)
            require(len(boxes)<=slots and all(not(m & ~h) for m,h in zip(masks,hit)),'Invalid control cover')
    return 3


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('action',choices=('run','audit','controls','replay'))
    ap.add_argument('--journal',type=Path,default=HERE/'completed14/three.tsv')
    ap.add_argument('--dual',type=Path,default=HERE/'completed14/three-dual.json.gz')
    ap.add_argument('--filter-journal',type=Path,default=HERE/'completed14/three-filter.tsv')
    ap.add_argument('--orbits',nargs='+',type=int,default=[19,18,15,4,2,11,6,9,17,14,3,1,10,8,12,5,13,16,7,0])
    ap.add_argument('--limit',type=int,help='Limit the number of searches in run or replay')
    ap.add_argument('--output',type=Path)
    a=ap.parse_args()
    require(len(set(a.orbits))==len(a.orbits) and all(0<=i<20 for i in a.orbits),'Invalid orbit list')
    with TemporaryDirectory() as temp:
        folder=Path(temp)
        board=Board(folder)
        binary=folder/'frontier'
        if a.action!='audit':
            subprocess.run(['c++','-std=c++20','-O3','-Wno-return-type',str(HERE/'frontier.cpp'),'-o',str(binary)],check=True)
        if a.action=='controls':
            print(controls(board,binary),'marked-rectangle controls passed')
            return
        if a.action=='replay':
            seen=receipts(a.journal)
            count=0
            for i in a.orbits:
                selected=sorted((e for j,e in seen if j==i),key=lambda e:parsed(seen[i,e])[5])
                if not selected: continue
                masks,w,marks=board.root(i)
                with solver(binary,board.path,11,masks,w) as run:
                    for e in selected:
                        if a.limit is not None and count>=a.limit:break
                        row=run(e)
                        line=' '.join([row[0],str(i),row[1],str(marks[e][0]),*row[2:]])
                        require(line==seen[i,e],'Replayed search tree differs')
                        count+=1
            print(count,'marked searches reproduced')
            return
        if a.action=='run':
            require(a.journal.resolve() != (HERE/'completed14/three.tsv').resolve(),'Choose a live journal for run')
            with a.journal.open('a') as log:
                fcntl.flock(log,fcntl.LOCK_EX)
                done=receipts(a.journal)
                count=0
                for i in a.orbits:
                    masks,w,marks=board.root(i)
                    print(f'Orbit {i}: {len(marks)} marked representatives',flush=True)
                    with solver(binary,board.path,11,masks,w) as run:
                        for e,(mass,load) in sorted(marks.items(),key=lambda it:(it[1][1],it[0])):
                            if (i,e) in done:
                                require(parsed(done[i,e])[2:4]==(mass,load),'Resumed decision differs')
                                continue
                            if a.limit is not None and count>=a.limit: return
                            row=run(e)
                            require(int(row[1])==e and int(row[2])==load,'Mark identifier or root load differs')
                            if row[0]=='COVER':
                                axes=list(map(int,row[8:]))
                                boxes=[*(board.maximum[j] for j in board.seeds[i][:-1]),board.other[e],
                                       *zip(axes[::2],axes[1::2],strict=True)]
                                require(len(boxes)<=14 and covered_rows(boxes)==list(ROWS),'Invalid full cover')
                                path=a.journal.with_suffix('.witness.json')
                                path.write_text(json.dumps(dict(orbit=i,mark=e,rectangles=boxes))+'\n')
                                print('Full cover verified and saved to',path,flush=True)
                                return
                            line=' '.join([row[0],str(i),row[1],str(mass),*row[2:]])
                            parsed(line)
                            print(line,file=log,flush=True)
                            os.fsync(log.fileno())
                            count+=1
            return
        from frontier_dual import certificates, check as check_dual
        from frontier_filter import obstruction, rows as filter_rows, sparse
        records=receipts(a.journal)
        quick=filter_rows(a.filter_journal)
        dual=certificates(a.dual)
        mat=sparse(board)
        require(set(a.orbits)==set(range(20)),'Audit requires all twenty roots')
        require(all(0<=i<20 for i,e in quick),'Invalid filtered root')
        summary=[]
        for i in sorted(a.orbits):
            masks,w,marks=board.root(i)
            observed={e:parsed(row) for (j,e),row in records.items() if j==i}
            require(all(e in marks and r[2:4]==marks[e] for e,r in observed.items()),'Invalid marked representative')
            filtered={e:claim for (j,e),claim in quick.items() if j==i}
            holes=np.array([bool(masks[r]>>c&1) for r,c in board.cells])
            w=np.array(w,dtype=np.int64)
            loads=mat@w
            for e,(m,kind,v) in filtered.items():
                require(e in marks and marks[e]==(m,loads[e]) and
                        obstruction(mat,holes,w,loads,e)==(kind,v),'One-step obstruction differs')
            witnesses={e:v for (j,e),v in dual.items() if j==i}
            for e,v in witnesses.items():
                require(e in marks,'Certificate for unknown marked rectangle')
                check_dual(mat,holes,w,loads,e,v)
            excluded=observed.keys() | filtered.keys() | witnesses.keys()
            summary.append(dict(orbit=i,maximum=board.seeds[i][:-1],maximum_triples=board.seeds[i][-1],
                                marks=len(marks),physical_marks=sum(m for m,_ in marks.values()),
                                excluded=len(excluded),excluded_physical_marks=sum(marks[e][0] for e in excluded),
                                search_states=sum(r[5] for r in observed.values())))
        raw=''.join(records[key]+'\n' for key in sorted(records)).encode()
        quick_raw=''.join(' '.join(map(str,(*key,*quick[key])))+'\n' for key in sorted(quick)).encode()
        result=dict(orbits=summary,excluded_marked_representatives=len(records.keys() | quick.keys() | dual.keys()),
                    total_marked_representatives=sum(r['marks'] for r in summary),search_decisions=len(records),
                    direct_obstructions=len(quick),dual_certificates=len(dual),
                    dual_sha256=sha256(a.dual.read_bytes()).hexdigest(),
                    search_states=sum(r['search_states'] for r in summary),decision_sha256=sha256(raw).hexdigest(),
                    filter_sha256=sha256(quick_raw).hexdigest(),
                    excluded_triple_orbits=[r['orbit'] for r in summary if r['marks']==r['excluded']])
        if a.output:a.output.write_text(json.dumps(result,indent=2)+'\n')
        elif a.journal.resolve()==(HERE/'completed14/three.tsv').resolve():
            require(result==json.loads((HERE/'frontier-three.json').read_bytes()),'Published child receipt differs')
        print(result['excluded_marked_representatives'],'of',result['total_marked_representatives'],
              'marked representatives excluded;',len(result['excluded_triple_orbits']),'complete triple orbits')


if __name__=='__main__': main()
