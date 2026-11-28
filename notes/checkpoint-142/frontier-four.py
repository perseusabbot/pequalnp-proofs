"""Audit the complete size-14 four-maximum journal and independent coloring receipts."""
import argparse
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import numpy as np
from scipy.sparse import csr_matrix

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'checkpoint-141'))
from four import ROWS, covered_rows, prepare, read_rows, require, six_rectangles
from rectangles import bits, maximal_rectangles


def audit(folder):
    _,seeds,weights=prepare(folder)
    records=read_rows(HERE/'completed14/four.tsv',seeds)
    old=read_rows(HERE.parent/'checkpoint-141/completed/four.tsv',seeds)
    maximum=six_rectangles()
    ordinary=sorted(maximal_rectangles()-set(maximum))
    cells=[(r,c) for r,row in enumerate(ROWS) for c in bits(row)]
    index={cell:i for i,cell in enumerate(cells)}
    entries=[[index[r,c] for r in bits(a) for c in bits(b)] for a,b in ordinary]
    mat=csr_matrix((np.ones(sum(map(len,entries)),dtype=np.int64),np.concatenate(entries),
                    np.cumsum([0,*map(len,entries)])),shape=(25067,336))
    require(len(records)==235 and sum(s[-1] for s in seeds)==comb(168,4),'Incomplete four-maximum stratum')
    live_raw=(HERE/'completed14/four.tsv').read_bytes()
    canonical=''.join(records[i]+'\n' for i in sorted(records)).encode()
    require(live_raw==canonical,'Journal is not canonical')
    for i,(ids,vectors,initial) in enumerate(weights):
        hit=covered_rows([maximum[h] for h in ids])
        remaining=np.array([not(hit[r]>>c&1) for r,c in cells])
        allowed=np.ones(len(ordinary),dtype=bool)
        for v in vectors:
            require(all(type(x) is int and 0<=x<=1000000 for x in v),'Bad root weight')
            w=np.array(v,dtype=np.int64)
            require(not np.any(w[~remaining]),'Root weights use covered cells')
            loads=mat@w
            cap=loads[allowed].max(initial=0)
            allowed &= loads+9*cap>=w.sum()
        require(allowed.sum()==initial==int(records[i].split()[-1]),'Initial candidate pool differs')
    for i,row in old.items():
        if row.split()[0]==records[i].split()[0]:
            require(row==records[i],'A previously published deterministic decision changed')
    raw=(HERE/'completed14/four-unrestricted.tsv').read_bytes()
    prior=(HERE.parent/'checkpoint-141/completed/four-unrestricted.tsv').read_bytes()
    require(raw.startswith(prior),'Prior unrestricted outputs changed')
    checks=[]
    for i,line in enumerate(raw.decode().splitlines()):
        kind,idx,mass,holes,states=line.split()
        hit=covered_rows([maximum[h] for h in seeds[i][:-1]])
        n=sum((a & ~b).bit_count() for a,b in zip(ROWS,hit))
        require(kind=='EXCLUDED' and int(idx)==i and int(mass)==seeds[i][-1]
                and int(holes)==n and int(states)>0,'Unrestricted cross-check differs')
        checks.append((int(mass),int(states)))
    paired=json.loads((HERE.parent/'checkpoint-141/four-sample.json').read_bytes())
    for mode,rows in paired.items():
        for row in rows:
            fields=row.split()
            i=int(fields[1])
            require(fields[0]=='EXCLUDED' and int(fields[-1])==int(records[i].split()[-1]),'Sample differs')
            if records[i].split()[0]==mode:
                require(records[i]==mode+' '+row,'Sample counters differ')
    result=dict(excluded_orbits=len(records),represented_four_subsets=sum(s[-1] for s in seeds),
                search_states=sum(int(row.split()[3]) for row in records.values()),
                decision_sha256=sha256(canonical).hexdigest(),independently_rebuilt_candidate_pools=len(records),
                new_orbits=sorted(set(records)-set(old)),same_mode_and_counters=sum(records[i]==row for i,row in old.items()),
                prior_orbits_with_second_mode=sorted(i for i in old if old[i].split()[0]!=records[i].split()[0]),
                unrestricted=dict(orbits=len(checks),represented_four_subsets=sum(m for m,_ in checks),
                                  search_states=sum(n for _,n in checks),decision_sha256=sha256(raw).hexdigest()))
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    with TemporaryDirectory() as folder: result=audit(Path(folder))
    if args.output: args.output.write_text(json.dumps(result,indent=2)+'\n')
    else: require(result==json.loads((HERE/'frontier-four.json').read_bytes()),'Published receipt differs')
    print(result['excluded_orbits'],'fixed-four-maximum orbits verified;',result['unrestricted']['orbits'],
          'separate unrestricted coloring receipts')
