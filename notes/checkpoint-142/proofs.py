"""Rebuild the current proofs and their transitive checkpoint dependencies against the pinned upstream."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import re
from shutil import copyfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
NOTES = HERE.parent


def sources():
    """Resolve each local import to exactly one checked-in source file."""
    locations = {}
    for path in NOTES.glob('checkpoint-*/src/*.lean'):
        number = int(path.parents[1].name.removeprefix('checkpoint-'))
        if number <= 142:
            locations.setdefault(path.stem, []).append(path)
    pending = list((HERE / 'src').glob('*.lean'))
    modules = {}
    while pending:
        path = pending.pop()
        if path.stem in modules:
            continue
        modules[path.stem] = path
        for line in path.read_text().splitlines():
            match = re.match(r'^(?:(?:public|private|meta) )*import (.*)$', line)
            if not match:
                continue
            for name in match[1].split('--', 1)[0].split():
                if name == 'Mathlib' or name.startswith(('Mathlib.', 'PEqualNP.')):
                    continue
                choices = locations.get(name, [])
                if len(choices) != 1:
                    raise ValueError(f'Expected one checkpoint source for {name} imported by {path.name}')
                pending.append(choices[0])
    if not modules:
        raise ValueError('No proof modules found')
    return modules


if __name__ == '__main__':
    spec = spec_from_file_location('proof_audit', NOTES / 'checkpoint-135/replay.py')
    audit = module_from_spec(spec)
    spec.loader.exec_module(audit)
    with TemporaryDirectory() as folder:
        audit.HERE = Path(folder)
        src = audit.HERE / 'src'
        src.mkdir()
        for name, source in sources().items():
            copyfile(source, src / (name + '.lean'))
        audit.main()
