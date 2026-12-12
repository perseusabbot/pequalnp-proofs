"""Build the Checkpoint 148 search with one extra step at ten remaining slots."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent/'checkpoint-148'
sys.path.insert(0, str(PRIOR))
from fourteen import Board, certificates, controls, parsed, query, receipts, require, sparse
from frontier import ROWS, covered_rows


def compile_engine(folder, fast, exercise=False):
    # The old source remains unchanged. Insert the method and one call at
    # unique, hash-checked positions, retaining the original entry point.
    source = (PRIOR/'marked.cpp').read_bytes()
    require(sha256(source).hexdigest() == '75ca30254f743cf6a147cb40f31195cbedfda1fa91f1e49a3815db983ec4e75a',
            'The inherited engine changed')
    code = source.decode()
    insert = '    bool solve('
    call = '        auto &postings = storage[slots];'
    require(code.count(insert) == code.count(call) == 1, 'Unrecognized source layout')
    code = code.replace(insert, (HERE/'reweight.inc').read_text()+'\n'+insert)
    # Small-board controls use the same update at every nonempty depth.
    condition = 'true' if exercise else 'slots == 10 && c.size() > 500 && area > 100'
    step = '''        if (CONDITION) {
            rebalance(holes, w, c, slots, total, area);
            if (!filter(c, total, area, slots)) { ++terminal; return false; }
        }
'''
    code = code.replace(call, step.replace('CONDITION', condition)+call)
    out = folder/('fast' if fast else 'standard')
    cpp = out.with_suffix('.cpp')
    cpp.write_text(code)
    subprocess.run(['c++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-DFAST_PASS='+str(int(fast)),
                    str(cpp), '-o', str(out)], check=True)
    return out
