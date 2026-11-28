"""Replay every marked-case weight and cell certificate with the subset-closure C++ inventory."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from frontier import Board,HERE,require
from frontier_dual import certificates
from frontier_filter import rows


def verify(folder):
    board=Board(folder)
    dual=certificates(HERE/'completed14/three-dual.json.gz')
    filter_data=rows(HERE/'completed14/three-filter.tsv')
    command=folder/'certificate-check'
    subprocess.run(['c++','-std=c++20','-O3','-Wno-return-type',str(HERE/'frontier_certificates.cpp'),
                    '-o',str(command)],check=True)
    requests=[]
    for i,seed in enumerate(board.seeds):
        _,w,marks=board.root(i)
        for e in sorted(marks):
            if (i,e) in dual:
                requests.append(([i,e,*seed[:-1],'dual',0,*w,*dual[i,e]],(i,e,'dual')))
            if (i,e) in filter_data:
                mass,kind,value=filter_data[i,e]
                require(mass==marks[e][0],'Mark multiplicity differs')
                requests.append(([i,e,*seed[:-1],kind,value,*w],(i,e,kind)))
    require(len(requests)==len(dual)+len(filter_data),'Unknown mark in certificates')
    data=''.join(' '.join(map(str,values))+'\n' for values,_ in requests)
    output=subprocess.check_output([command,board.path],input=data,text=True)
    replies=output.splitlines()
    require(len(replies)==len(requests),'Missing verdict')
    by_root={}
    for line,(_,expected) in zip(replies,requests,strict=True):
        fields=line.split()
        i,e,kind=int(fields[0]),int(fields[1]),fields[2]
        require((i,e,kind)==expected,'Returned wrong marked case')
        by_root.setdefault(i,set()).add(e)
    complete=[]
    for i,verified in sorted(by_root.items()):
        _,_,marks=board.root(i)
        if verified==set(marks):complete.append(i)
    return dict(dual_certificates=len(dual),filter_obstructions=len(filter_data),complete_triple_orbits=complete,
                transcript_sha256=sha256(output.encode()).hexdigest())


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    with TemporaryDirectory() as d:result=verify(Path(d))
    if args.output:args.output.write_text(json.dumps(result,indent=2)+'\n')
    else:require(result==json.loads((HERE/'frontier-crosscheck.json').read_bytes()),'Published cross-check differs')
    print(result['dual_certificates'],'integer weight certificates and',result['filter_obstructions'],
          'filter obstructions verified. Complete triple orbits:',result['complete_triple_orbits'])
