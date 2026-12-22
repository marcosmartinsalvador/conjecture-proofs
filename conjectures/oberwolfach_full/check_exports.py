"""Reproduce the Lean certificates without modifying the checkout."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
GENERATORS = ('lean_data', 'lean_tiles', 'lean_caps', 'lean_fares', 'lean_windows')


def imports():
    todo = ['Proof']
    seen = set()
    while todo:
        module = todo.pop()
        if module not in seen:
            seen.add(module)
            for line in (HERE/(module+'.lean')).read_text().splitlines():
                if line.startswith('import conjectures.oberwolfach_full.'):
                    todo.append(line.rsplit('.', 1)[1])
    return seen


def check():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp)/HERE.name
        target.mkdir()
        for module in (*GENERATORS, 'layout', 'carriers', 'paired', 'windows'):
            shutil.copyfile(HERE/(module+'.py'), target/(module+'.py'))
        for data in ('patterns', 'split', 'carriers', 'pairs', 'windows', 'leftovers'):
            shutil.copyfile(HERE/(data+'.jsonl'), target/(data+'.jsonl'))
        rotate = HERE.parent/'oberwolfach_three'/'rotate.py'
        (target.parent/rotate.parent.name).mkdir()
        shutil.copyfile(rotate, target.parent/rotate.parent.name/rotate.name)
        for script in GENERATORS:
            subprocess.run([sys.executable, '-E', script+'.py'], cwd=target, check=True)
        generated = {p.stem for p in target.glob('*.lean')}
        expected = {p.stem for p in HERE.glob('*.lean') if p.stem.startswith(
            ('Parts', 'Ends', 'Rates', 'Cases'))} | {'Ledgers', 'Leftovers'}
        if expected != generated:
            raise ValueError(f'Unexpected file set: {sorted(expected ^ generated)}')
        missing = generated - imports()
        if missing:
            raise ValueError(f'Unimported certificates: {sorted(missing)}')
        for module in sorted(generated):
            name = module+'.lean'
            if (HERE/name).read_bytes() != (target/name).read_bytes():
                raise ValueError(f'Regenerated {name} differs from the checked-in version')
        print(f'All {len(generated)} generated Lean files match and are imported by Proof.')


if __name__ == '__main__':
    check()
