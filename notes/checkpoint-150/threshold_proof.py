"""Replay the skew and degree inequalities, including all parent modules."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def verify(upstream, notes, source, build):
    project = upstream.resolve()/'lean'
    require((project/'lean-toolchain').read_text().strip().endswith('v4.36.0'), 'Use Lean 4.36.0')
    env = dict(os.environ, LEAN_NUM_THREADS='1')

    def run(*cmd):
        p = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
        require(p.returncode == 0, p.stdout + p.stderr)
        return p.stdout + p.stderr

    lean = Path(run('lake', 'env', 'which', 'lean').strip())
    paths = run('lake', 'env', 'printenv', 'LEAN_PATH').strip().split(os.pathsep)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [build, *((project/x).resolve() for x in paths)]))
    modules = [notes/'checkpoint-141/src/RankBound.lean',
               notes/'checkpoint-142/src/ShapeConcentration.lean',
               notes/'checkpoint-148/src/ShiftedTrace.lean',
               *[source/(name+'.lean') for name in ('Skew', 'Residue', 'Degree', 'Threshold')]]
    reports = {}
    for module in modules:
        name = module.stem
        expected = re.findall(r'^#print axioms (\S+)', module.read_text(), re.M)
        out = run(lean, '-j1', '-R', module.parent, '-o', build/(name+'.olean'), module)
        require('warning:' not in out and 'error:' not in out, out)
        printed = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", out)
        require(len(printed) == len(expected) > 0 and
                all(n.endswith('.'+e) for e, (n, _) in zip(expected, printed)), out)
        for decl, axioms in printed:
            require(not axioms or set(axioms.split(', ')) <= STANDARD, f'Extra axioms in {decl}')
        checked = run(lean.with_name('leanchecker'), '-v', name)
        require('replaying '+name in checked, checked)
        reports[name] = dict(sha256=sha256(module.read_bytes()).hexdigest(),
                             declarations=[n for n, _ in printed],
                             axioms=sorted({a for _, raw in printed if raw for a in raw.split(', ')}),
                             object_replayed=True)
    return reports


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('upstream', type=Path)
    parser.add_argument('--notes', type=Path, default=HERE.parent)
    parser.add_argument('--source', type=Path, default=HERE/'src')
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        results = verify(args.upstream, args.notes.resolve(), args.source.resolve(), Path(directory))
    print(json.dumps(results, indent=2))
