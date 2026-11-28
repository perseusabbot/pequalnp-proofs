"""Find and replay one-step integer obstructions for marked ordinary rectangles."""
import argparse
import fcntl
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import numpy as np
from scipy.sparse import csr_matrix

from frontier import Board, HERE, require


def sparse(board):
    rows,cols=np.nonzero(board.postings!=336)
    return csr_matrix((np.ones(len(rows),dtype=np.int32),(rows,board.postings[rows,cols])),shape=(25067,336))


def obstruction(mat,holes,w,loads,e):
    # A companion must supply enough residual weight and area even when all other slots attain their maxima.
    next_holes=holes.copy()
    next_holes[mat.indices[mat.indptr[e]:mat.indptr[e+1]]]=False
    weights=w*next_holes
    need=int(weights.sum())
    area=int(next_holes.sum())
    residual=mat@weights
    fresh_area=mat@next_holes.astype(np.int32)
    cap=loads[e]
    pool=(loads<=cap)&(residual+9*cap>=need)&(fresh_area>0)
    pool[e]=False
    for _ in range(10):
        idx=np.flatnonzero(pool)
        if not len(idx):return ('empty',0)
        peak=int(residual[idx].max())
        max_area=int(fresh_area[idx].max())
        if 10*peak<need: return ('weight',peak)
        if 10*max_area<area: return ('area',max_area)
        keep=pool&(residual+9*peak>=need)&(fresh_area+9*max_area>=area)
        if np.array_equal(keep,pool): break
        pool=keep
    present=mat.T@pool.astype(np.int32)
    missing=np.flatnonzero(next_holes & (present==0))
    if len(missing): return ('cell',int(missing[0]))


def rows(path):
    data={}
    if path.is_file():
        for line in path.read_text().splitlines():
            i,e,m,kind,v=line.split()
            i,e,m,v=map(int,(i,e,m,v))
            require((i,e) not in data and kind in ('area','empty','cell','weight') and m>0 and v>=0,'Malformed filter receipt')
            data[i,e]=(m,kind,v)
    return data


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('action',choices=('run','audit'))
    ap.add_argument('--journal',type=Path,default=HERE/'completed14/three-filter.tsv')
    ap.add_argument('--orbits',type=int,nargs='+',default=[18,4,15,17,5,3,13,2,19,0,1,6,7,8,9,10,11,12,14,16])
    a=ap.parse_args()
    require(len(set(a.orbits))==len(a.orbits) and all(0<=i<20 for i in a.orbits),'Invalid orbit list')
    if a.action=='run':
        require(a.journal.resolve()!=(HERE/'completed14/three-filter.tsv').resolve(),'Choose a live filter journal')
    with TemporaryDirectory() as d:
        board=Board(Path(d))
        mat=sparse(board)
        with a.journal.open('a' if a.action=='run' else 'r') as out:
            if a.action=='run':fcntl.flock(out,fcntl.LOCK_EX)
            known=rows(a.journal)
            require(all(i in a.orbits for i,e in known),'Journal contains an unrequested root')
            for i in a.orbits:
                masks,w,marks=board.root(i)
                holes=np.array([bool(masks[r]>>c&1) for r,c in board.cells])
                w=np.array(w,dtype=np.int64)
                loads=mat@w
                required={e for j,e in known if j==i}
                require(required<=marks.keys(),'Journal contains unknown mark')
                order=sorted(marks,key=lambda e:(marks[e][1],e)) if a.action=='run' else sorted(required)
                found=0
                for e in order:
                    mass,load=marks[e]
                    require(int(loads[e])==load,'Sparse load differs')
                    result=obstruction(mat,holes,w,loads,e)
                    if e in required:
                        require(result and (mass,*result)==known[i,e],'Claimed one-step obstruction differs')
                    elif result:
                        print(i,e,mass,*result,file=out,flush=True)
                    if result:found+=1
                print(f'Orbit {i}: {found} direct obstructions among {len(order)} tested marks',flush=True)


if __name__=='__main__':main()
