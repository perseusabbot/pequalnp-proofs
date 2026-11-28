"""Recompute eight four-rectangle orbits with both search orders."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from four import HERE, MODES, ROWS, case, covered_rows, engine, prepare, read_rows, require, six_rectangles


def compare(d):
    board,seeds,data=prepare(d)
    saved=read_rows(HERE/'completed/four.tsv',seeds)
    maximum=six_rectangles()
    result={}
    for mode in MODES:
        decisions=[]
        with engine(d,board,mode) as run:
            for i in (0,5,15,31,52,74,179,196):
                ids,ws,pool=data[i]
                fixed=covered_rows([maximum[h] for h in ids])
                holes=[r & ~f for r,f in zip(ROWS,fixed)]
                line=run(case(i,10,28,holes,ws)).strip()
                fields=line.split()
                require(fields[:2]==['EXCLUDED',str(i)] and int(fields[-1])==pool,'Four-rectangle replay differs')
                if saved[i].split()[0]==mode:
                    require(saved[i]==mode+' '+line,'Recorded search tree differs')
                decisions.append(line)
        result[mode]=decisions
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--output',type=Path);a=ap.parse_args()
    with TemporaryDirectory() as folder:r=compare(Path(folder))
    if a.output:a.output.write_text(json.dumps(r,indent=2)+'\n')
    else:require(r==json.loads((HERE/'four-sample.json').read_bytes()),'Published sample changed')
    print('Eight fixed-four orbits excluded in both search orders')
