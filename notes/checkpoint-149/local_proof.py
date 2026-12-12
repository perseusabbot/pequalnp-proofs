"""Compile and replay every module of the standalone local multiplicity proof."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = ['Pivot', 'Board', 'Motions', 'PairData', 'PairBounds', 'PeakData', 'PeakBound']


def require(test, message):
    if not test:
        raise ValueError(message)


def verify(upstream, build):
    project = upstream.resolve() / 'lean'
    require((project / 'lean-toolchain').read_text().strip().endswith('v4.36.0'),
            'Use the pinned Lean 4.36.0 checkout')
    env = dict(os.environ, LEAN_NUM_THREADS='1')

    def run(*args):
        result = subprocess.run(args, cwd=project, env=env, capture_output=True, text=True)
        output = result.stdout + result.stderr
        require(result.returncode == 0, output)
        return output

    lean = Path(run('lake', 'env', 'which', 'lean').strip())
    paths = run('lake', 'env', 'printenv', 'LEAN_PATH').strip().split(os.pathsep)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [build, *((project / p).resolve() for p in paths)]))
    reports = {}
    for name in MODULES:
        source = HERE / 'src' / (name + '.lean')
        labels = re.findall(r'^#print axioms (\S+)', source.read_text(), re.M)
        out = run(lean, '-j1', '-R', source.parent, '-o', build / (name+'.olean'), source)
        require('warning:' not in out and 'error:' not in out, out)
        found = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", out)
        require(len(found) == len(labels) > 0 and
                all(n == 'Checkpoint149.' + label for label, (n, _) in zip(labels, found)), out)
        axioms = sorted({a for _, raw in found if raw for a in raw.split(', ')})
        require(set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, 'Unexpected axioms')
        checked = run(lean.with_name('leanchecker'), '-v', name)
        require('replaying ' + name in checked, checked)
        reports[name] = dict(sha256=sha256(source.read_bytes()).hexdigest(),
                             checked_declarations=[n for n, _ in found], axioms=axioms,
                             object_replayed=True)
    return reports


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('upstream', type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = verify(args.upstream, Path(tmp))
    print(json.dumps(report, indent=2))
