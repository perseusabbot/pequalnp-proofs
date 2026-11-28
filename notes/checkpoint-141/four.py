"""Replay or resume four fixed maximum rectangles and ten exceptional rectangles at size 14."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import fcntl
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from threading import Event, Lock
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'checkpoint-140'))
from replay import anchors, program
from input_data import ROWS, geometry, require
from rectangles import covered_rows,six_rectangles

MODES = ('standard','tight')


def case(i, budget, cap, holes, weights):
    return ' '.join(map(str,[i,budget,cap,len(weights),*holes,*[w for v in weights for w in v]]))+'\n'


@contextmanager
def engine(folder, board, mode):
    binary=folder/'cover'
    if not binary.is_file():
        subprocess.run(['c++','-std=c++20','-O3',str(HERE/'cover.cpp'),'-o',str(binary)],check=True)
    cmd=[binary,board]+(['--tight'] if mode=='tight' else [])
    with subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
        def run(data):
            p.stdin.write(data)
            p.stdin.flush()
            row=p.stdout.readline()
            require(row.endswith('\n'),'Solver stopped without a complete decision')
            return row
        try:
            yield run
        finally:
            p.stdin.close()
            require(p.wait()==0,'Solver failed')


def control(run):
    fifteen=json.loads((HERE.parent/'checkpoint-134/board.json').read_bytes())['published_fifteen']
    require(covered_rows(fifteen)==list(ROWS),'Fifteen-rectangle cover changed')
    cases=[(0,36,[0]*21,True)]
    for n in [1,2,3]:
        filled=covered_rows(fifteen[:-n])
        cases.append((n,36,[r & ~f for r,f in zip(ROWS,filled)],True))
    maxrow,maxcol=six_rectangles()[0]
    full=[maxcol if maxrow>>i&1 else 0 for i in range(21)]
    cases.extend([(1,36,full,True),(1,28,full,False)])
    incompatible=[(0,1),(1,2),(2,12),(5,6),(6,7),(7,0),(16,5)]
    for size in [3,5,7]:
        masks=[0]*21
        for r,c in incompatible[:size]:masks[r]|=1<<c
        cases.extend([(size,28,masks,True),(size-1,28,masks,False)])
    cells=[(r,q) for r,row in enumerate(ROWS) for q in range(21) if row>>q&1]
    for i,(slots,cap,holes,yes) in enumerate(cases):
        weights=[int(bool(holes[r]>>q&1)) for r,q in cells]
        fields=run(case(i,slots,cap,holes,[weights])).split()
        require(int(fields[1])==i and fields[0]==('COVER' if yes else 'EXCLUDED'),'Control failed')
        if yes:
            axes=list(map(int,fields[7:]))
            boxes=list(zip(axes[::2],axes[1::2],strict=True))
            filled=covered_rows(boxes)
            require(len(boxes)<=slots and all(a.bit_count()*b.bit_count()<=cap for a,b in boxes)
                    and all(not(h & ~f or f & ~r) for h,f,r in zip(holes,filled,ROWS)),'Invalid control witness')
    return len(cases)


def prepare(folder):
    board=folder/'board'
    board.write_text(geometry())
    seeds=anchors(program('anchors',folder),board,4,folder/'orbits')
    data=json.loads(gzip.decompress((HERE/'completed/four-weights.json.gz').read_bytes()))
    require(len(seeds)==len(data)==235,'Four-rectangle orbit inventory differs')
    for (ids,weights,pool),seed in zip(data,seeds):
        require(ids==seed[:-1] and 0<=pool<=25067 and weights and all(len(w)==336 for w in weights),
                'Malformed root or wrong orbit')
    return board,seeds,data


def read_rows(path,seeds):
    records={}
    if path.is_file():
        for line in path.read_text().splitlines():
            mode,kind,i,*fields=line.split()
            i=int(i)
            require(mode in MODES and kind=='EXCLUDED' and 0<=i<len(seeds) and i not in records,'Unknown or repeated decision')
            nodes,terminal,empty,branches,pool=map(int,fields)
            require(nodes>0 and min(terminal,empty,branches,pool)>=0 and terminal+empty+branches<=nodes,
                    'Invalid decision counts')
            records[i]=line
    return records


def extend(board,folder,weights,seeds,journal,mode,requested,jobs):
    maximum=six_rectangles()
    # Build the executable once before concurrent readers start it.
    with engine(folder,board,mode):
        pass
    with journal.open('a') as out:
        fcntl.flock(out,fcntl.LOCK_EX)
        previous=read_rows(journal,seeds)
        pending=iter(sorted((i for i in requested if i not in previous),key=lambda i:(weights[i][2],i)))
        mutex,stop=Lock(),Event()
        def worker():
            try:
                with engine(folder,board,mode) as run:
                    while not stop.is_set():
                        with mutex:
                            i=next(pending,None)
                        if i is None:break
                        ids,ws,pool=weights[i]
                        fixed=[maximum[j] for j in ids]
                        holes=[r & ~f for r,f in zip(ROWS,covered_rows(fixed))]
                        row=run(case(i,10,28,holes,ws))
                        fields=row.split()
                        require(int(fields[1])==i and int(fields[6])==pool,'Wrong orbit identifier or initial pool')
                        if fields[0]=='COVER':
                            axes=list(map(int,fields[7:]))
                            boxes=fixed+list(zip(axes[::2],axes[1::2],strict=True))
                            require(len(boxes)<=14 and covered_rows(boxes)==list(ROWS),'Incomplete witness')
                            with mutex:
                                witness=journal.with_suffix(f'.{i}.witness.json')
                                witness.write_text(json.dumps(dict(orbit=i,rectangles=boxes))+'\n')
                                print('Size-14 witness saved to',witness,flush=True)
                            stop.set()
                            break
                        require(fields[0]=='EXCLUDED','Unrecognized verdict')
                        with mutex:
                            out.write(mode+' '+row)
                            out.flush()
            except BaseException:
                stop.set()
                raise
        with ThreadPoolExecutor(max_workers=jobs) as workers:
            futures=[workers.submit(worker) for _ in range(jobs)]
            for f in futures:f.result()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('action',choices=('controls','audit','run'))
    ap.add_argument('--journal',type=Path,help='Live output for run, or saved decisions for audit')
    ap.add_argument('--mode',choices=MODES,default='standard')
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--range',type=int,nargs=3,metavar=('START','STOP','STEP'),default=(0,235,1))
    ap.add_argument('--output',type=Path)
    a=ap.parse_args()
    if a.journal is None:
        a.journal=Path('four-live.tsv') if a.action=='run' else HERE/'completed/four.tsv'
    with TemporaryDirectory() as folder:
        d=Path(folder)
        board,seeds,weights=prepare(d)
        if a.action=='controls':
            for mode in MODES:
                with engine(d,board,mode) as run:
                    print(mode,control(run),'positive and negative controls passed')
            return
        records=read_rows(a.journal,seeds)
        if a.action=='run':
            start,stop,step=a.range
            require(0<=start<=stop<=235 and step>0,'Invalid orbit range')
            require(a.jobs>0,'At least one worker is required')
            extend(board,d,weights,seeds,a.journal,a.mode,range(start,stop,step),a.jobs)
            records=read_rows(a.journal,seeds)
        raw=''.join(records[i]+'\n' for i in sorted(records)).encode()
        result=dict(excluded_orbits=len(records),total_orbits=len(seeds),
                    represented_four_subsets=sum(seeds[i][-1] for i in records),
                    total_four_subsets=sum(s[-1] for s in seeds),
                    search_states=sum(int(v.split()[3]) for v in records.values()),
                    ids=sorted(records),decision_sha256=sha256(raw).hexdigest())
        for i,line in records.items():
            require(int(line.split()[-1])==weights[i][2],'Pool cardinality differs from the recorded orbit')
        if a.action=='audit' and a.journal==HERE/'completed/four.tsv':
            maximum=six_rectangles()
            independent=(HERE/'completed/four-unrestricted.tsv').read_bytes()
            raw=independent.splitlines()
            all_states=physical=0
            for i,line in enumerate(raw):
                kind,idx,mass,holes,states=line.split()
                filled=covered_rows([maximum[j] for j in seeds[i][:-1]])
                needed=sum((r & ~f).bit_count() for r,f in zip(ROWS,filled))
                require(kind==b'EXCLUDED' and int(idx)==i and i in records and int(mass)==seeds[i][-1]
                        and int(holes)==needed and int(states)>0,'Invalid unrestricted check')
                all_states+=int(states);physical+=int(mass)
            result['unrestricted']=dict(orbits=len(raw),physical_four_subsets=physical,search_states=all_states,
                                        decision_sha256=sha256(independent).hexdigest())
        if a.output:a.output.write_text(json.dumps(result,indent=2)+'\n')
        elif a.action=='audit' and a.journal==HERE/'completed/four.tsv':
            require(result==json.loads((HERE/'four.json').read_bytes()),'Published four-rectangle receipt differs')
        print(result['excluded_orbits'],'of',len(seeds),'orbits excluded;',result['represented_four_subsets'],'four-subsets')


if __name__=='__main__':
    main()
