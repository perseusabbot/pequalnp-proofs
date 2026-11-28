"""Check ten-companion weight certificates after choosing a heaviest ordinary rectangle."""
import gzip
import json
import numpy as np

from frontier import require


def certificates(path):
    data=json.loads(gzip.decompress(path.read_bytes()))
    result={}
    for i,e,w in data:
        require(type(i) is int and 0<=i<20 and type(e) is int and 0<=e<25067
                and (i,e) not in result and len(w)==336
                and all(type(x) is int and 0<=x<=1000000 for x in w),'Malformed dual certificate')
        result[i,e]=w
    return result


def companion_pool(mat,holes,weights,loads,e):
    active=holes.copy()
    active[mat.indices[mat.indptr[e]:mat.indptr[e+1]]]=False
    w=weights*active
    total=w.sum()
    residual=mat@w
    ordinary=(loads<=loads[e]) & (residual+9*loads[e]>=total)
    ordinary[e]=False
    area=int(active.sum())
    sizes=mat@active.astype(np.int32)
    for _ in range(25):
        cap=int(residual[ordinary].max(initial=0))
        height=int(sizes[ordinary].max(initial=0))
        keep=ordinary & (residual+9*cap>=total) & (sizes+9*height>=area) & (sizes>0)
        if np.array_equal(keep,ordinary):break
        ordinary=keep
    return active,ordinary


def check(mat,holes,weights,loads,e,raw):
    active,ordinary=companion_pool(mat,holes,weights,loads,e)
    v=np.array(raw,dtype=np.int64)
    require(not np.any(v[~active]),'Certificate weights a covered cell')
    cap=int((mat@v)[ordinary].max(initial=0))
    require(v.sum()>10*cap,'Companions could supply the certificate weight')


def find(mat,active,ordinary,seconds):
    """Use a small LP to suggest weights and accept only an exact integer inequality."""
    import time
    from scipy.optimize import linprog
    matrix=mat[ordinary,:][:,active].tocsr()
    nrows,ncols=matrix.shape
    if not nrows or not np.all(matrix.sum(axis=0)):return None
    cuts=np.unique(np.r_[np.argmax(matrix.toarray(),axis=0),np.arange(0,nrows,max(1,nrows//128))])
    start=time.process_time()
    for _ in range(20):
        sol=linprog(-np.ones(ncols),A_ub=matrix[cuts,:],b_ub=np.ones(len(cuts)),
                    bounds=(0,1),method='highs',options={'threads':1})
        if not sol.success:return None
        v=np.rint(sol.x*100000).astype(np.int64)
        loads=matrix@v
        if v.sum()>10*loads.max():
            for scale in (1,2,3,4,5,8,10,20,30,50,100,1000):
                small=np.rint(sol.x*scale).astype(np.int64)
                if small.sum()>10*(matrix@small).max():
                    v=small
                    break
            full=np.zeros(336,dtype=np.int64)
            full[active]=v
            return full.tolist()
        violated=np.flatnonzero(loads>100002)
        if not len(violated) or v.sum()<999990 or time.process_time()-start>seconds:return None
        cuts=np.union1d(cuts,violated[np.argsort(loads[violated])[-250:]])


def main():
    import argparse
    import fcntl
    import os
    from pathlib import Path
    from tempfile import TemporaryDirectory
    import warnings
    from frontier import Board
    from frontier_filter import sparse

    ap=argparse.ArgumentParser(description='Discover integer certificates in a resumable JSON-lines journal.')
    ap.add_argument('journal',type=Path)
    ap.add_argument('--orbits',type=int,nargs='+',default=[18,15,4,19,2,11,6,9,17,14,3,1,10,8,12,5,13,16,7,0])
    ap.add_argument('--limit',type=int,help='Limit new attempts')
    ap.add_argument('--seconds',type=float,default=4,help='CPU-time target per mark')
    a=ap.parse_args()
    require(a.seconds>0 and len(set(a.orbits))==len(a.orbits) and all(0<=i<20 for i in a.orbits),'Invalid search settings')
    warnings.filterwarnings('ignore',message='Unrecognized options')
    with TemporaryDirectory() as temp, a.journal.open('a+') as log:
        fcntl.flock(log,fcntl.LOCK_EX)
        log.seek(0)
        done={}
        for line in log:
            i,e,weights=json.loads(line)
            require((i,e) not in done,'Repeated mark')
            done[i,e]=weights
        board=Board(Path(temp))
        mat=sparse(board)
        attempted=0
        for i in a.orbits:
            masks,w,marks=board.root(i)
            holes=np.array([bool(masks[r]>>c&1) for r,c in board.cells])
            w=np.array(w,dtype=np.int64)
            loads=mat@w
            for e in sorted(marks,key=lambda e:(marks[e][1],e)):
                if (i,e) in done:
                    if done[i,e] is not None:check(mat,holes,w,loads,e,done[i,e])
                    continue
                if a.limit is not None and attempted>=a.limit:return
                active,ordinary=companion_pool(mat,holes,w,loads,e)
                result=find(mat,active,ordinary,a.seconds)
                if result is not None:check(mat,holes,w,loads,e,result)
                print(json.dumps([i,e,result],separators=(',',':')),file=log,flush=True)
                os.fsync(log.fileno())
                attempted+=1


if __name__=='__main__':main()
