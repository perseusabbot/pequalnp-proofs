"""Rebuild the complete modular proof of the thirteen-rectangle lower bound."""
import argparse
from pathlib import Path
from shutil import copyfile
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import partners
from importlib.util import module_from_spec, spec_from_file_location


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sources(upstream, generated):
    previous = load('checkpoint145_proofs', HERE.parent / 'checkpoint-145/proofs.py')
    inherited = previous.sources(upstream, generated / 'previous')
    summary = partners.generate(upstream / 'lean/PEqualNP/Outside/L_meta_9338.lean', generated)
    current = {f.stem: f for f in (HERE / 'src').glob('*.lean')}
    for name in summary['generated_source_sha256']:
        file = generated/name
        if file.stem in current:
            raise ValueError('Generated source would replace a handwritten module')
        current[file.stem] = file
    if current.keys() & inherited.keys():
        raise ValueError('A module would shadow an inherited proof')
    import json
    card = json.loads((HERE / 'card.json').read_bytes())
    target = 'theorem '+card['module']+' : ('+card['statement']+') := by'
    if target not in current['RectangleLowerBound'].read_text().splitlines():
        raise ValueError('Final theorem differs from the published statement')
    return {**inherited, **current}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('upstream', type=Path)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    subprocess.run(['lake','build','+PEqualNP.Outside.L_meta_9351'], cwd=args.upstream.resolve()/'lean', check=True)
    audit = load('lean_audit', HERE.parent / 'checkpoint-135/replay.py')
    with TemporaryDirectory() as name:
        audit.HERE = Path(name)
        src = audit.HERE / 'src'
        src.mkdir()
        for mod, file in sources(args.upstream.resolve(),audit.HERE/'generated').items():
            copyfile(file,src/(mod+'.lean'))
        audit.main()
