"""Compare the formal inputs, posted matrix, and integer proof packet."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'checkpoint-140'))
from weights import PIN, ROWS, positions, require


def audit(matrix):
    source=matrix.read_bytes()
    require(sha256(source).hexdigest()==PIN,'Unexpected upstream board source')
    row_pattern=r'\[([\d, ]+)\]'
    def integers(s):return [int(n) for n in s.split(',')]
    board=integers(re.search(r'^def incidence : List Nat := '+row_pattern,source.decode(),re.M).group(1))
    rank=(HERE/'src/RankBound.lean').read_text()
    require(integers(re.search(r'def incidence : List Nat :=\s*'+row_pattern,rank).group(1))==board,'Rank proof board differs')
    target=json.loads((HERE/'target.json').read_bytes())['body']
    posted=[integers(s) for s in re.findall(row_pattern,target['statement']) if ',' in s]
    require(target['id']=='L-meta-9345' and posted==[board,board],'Posted gap uses a different matrix')
    require([((1<<21)-1)^r for r in board]==list(ROWS),'Coordinate enumeration differs')
    cells=[(p,q) for p,r in enumerate(ROWS) for q in positions(r)]
    triples=json.loads(gzip.decompress((HERE/'completed/triples.json.gz').read_bytes()))
    columns=[r['w'] for r in triples]+[w for r in triples for _,w in r.get('children',[])]
    require(len(columns)==113,'Unexpected number of certificates')
    lean=(HERE/'src/TripleWeights.lean').read_text()
    digits=re.search(r'(?m)^def wheels141 : Array Nat := #\[([0-9,]+)\]$',lean).group(1).split(',')
    # Read the long decimal constants in bounded-size pieces on every Python version.
    def decimal(s):
        n=0
        for i in range(0,len(s),9):
            piece=s[i:i+9];n=n*10**len(piece)+int(piece)
        return n
    wheels=[decimal(s) for s in digits]
    require(len(wheels)==21 and all(x.bit_length()<=19*113*21 for x in wheels),'Invalid packed wheel')
    for p in range(21):
        for q in range(21):
            packed=(wheels[(q-p)%21]>>(19*113*p)) & ((1<<(19*113))-1)
            if (p,q) in cells:
                idx=cells.index((p,q))
                expected=sum(w[idx]<<(19*j) for j,w in enumerate(columns))
            else:expected=0
            require(packed==expected,'A Lean weight differs from the integer packet')
    return dict(upstream_board_sha256=PIN,posted_matrix_copies=len(posted),legal_cells=len(cells),
                weight_columns=len(columns),compared_cell_weights=441*len(columns),
                standalone_rank_source_bytes=len(rank.encode()))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('matrix',type=Path);ap.add_argument('--output',type=Path)
    a=ap.parse_args();r=audit(a.matrix)
    if a.output:a.output.write_text(json.dumps(r,indent=2)+'\n')
    else:require(r==json.loads((HERE/'inputs.json').read_bytes()),'Published input receipt differs')
    print(r['compared_cell_weights'],'formal weights and both copies of the posted board checked')
