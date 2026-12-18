"""Generate only local imports of Phase4ASparse and Phase4ABox, in scratch space."""
from concurrent.futures import ThreadPoolExecutor
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path
from tempfile import TemporaryDirectory
import filecmp
import os
import shutil
import subprocess
import sys

MASTER = Path(__file__).resolve().parent
BASE = MASTER.parent
ROOT = BASE.parents[1]
# verify.py stages a self-contained copy under .lake/bmv/generated.
EVIDENCE = BASE if (BASE / "all_n_cubic_v3").is_dir() else ROOT / "evidence/RefinedBMV"
SPARSE = 'lean_alln_sparse'
BOX = 'lean_alln_box'


def environment(work):
    env = os.environ.copy()
    try:
        if version('python-flint') == '0.9.0':
            return env
    except PackageNotFoundError:
        pass
    # Keep the pinned binary wheel private to this invocation.
    target = work/'dependencies'
    subprocess.run([sys.executable, '-B', '-m', 'pip', 'install', '--quiet',
                    '--disable-pip-version-check', '--no-cache-dir', '--no-deps',
                    '--only-binary=:all:', '--index-url', 'https://pypi.org/simple',
                    '--target', str(target), 'python-flint==0.9.0'], check=True)
    env['PYTHONPATH'] = str(target)
    return env


def prepare(work):
    for directory in (SPARSE, BOX, 'phase4a_design', 'all_n_cubic_complete', 'all_n_cubic_v3'):
        (work/directory).mkdir()
        source = EVIDENCE if directory.startswith('all_n_cubic') else BASE
        for path in (source / directory).glob('*.py'):
            shutil.copyfile(path, work/directory/path.name)
    for directory, names in (
        ('phase4a_design', ['certificate_tight_strips.json']),
        (SPARSE, ['Phase4AZeroCheck.lean', 'Phase4AWordSound.lean']),
        (BOX, ['BoxInputG.lean','BoxInputH.lean','BoxInputPData.lean','BoxInputQ.lean',
               'BoxTileColumns.lean']),
    ):
        for name in names:
            shutil.copyfile(BASE/directory/name, work/directory/name)


def closure(work, directory, root):
    # Existing sources are immutable. The scratch tree contains some extra
    # pilot modules and intermediate proofs that are not imported by the root.
    installed, staged = BASE/directory, work/directory
    external = {'Lean','InteriorForm','BivariateExpPoly','BivariateTailSound','FactoredSeriesSound'}
    pending = [root]
    seen = set()
    files = []
    while pending:
        name = pending.pop()
        if name in seen or name in external or name.startswith('Mathlib.'):
            continue
        if not name.isascii() or not name.isidentifier():
            raise ValueError(f'Unexpected local module {name!r}')
        seen.add(name)
        source = staged/(name+'.lean')
        dest = installed/source.name
        if dest.is_file():
            if source.exists() and not filecmp.cmp(source, dest, shallow=False):
                raise ValueError(f'Existing source differs: {directory}/{source.name}')
            source = dest
        elif source.is_file():
            files.append((source, dest))
        else:
            raise FileNotFoundError(f'Missing local module {directory}/{name}.lean')
        with source.open() as stream:
            for line in stream:
                line = line.split('--', 1)[0].strip()
                if line.startswith('import '):
                    pending.extend(line.split()[1:])
                elif line:
                    break
    print(f'{root}: {len(seen)} local modules, {len(files)} new sources', flush=True)
    return files


def main():
    with TemporaryDirectory(dir=MASTER, prefix='.generate-') as folder:
        work = Path(folder)
        prepare(work)
        env = environment(work)

        def run(directory, script):
            print(f'Generating {directory}/{script}', flush=True)
            subprocess.run([sys.executable, '-B', '-u', script], cwd=work/directory,
                           env=env, check=True)

        with ThreadPoolExecutor(max_workers=3) as workers:
            tasks = [workers.submit(run, directory, script) for directory,script in (
                (SPARSE,'regenerate.py'), (BOX,'make_leading_eighteen.py'),
                (BOX,'regenerate_products.py'))]
            for task in tasks:
                task.result()
        files = closure(work, SPARSE, 'Phase4ASparse') + closure(work, BOX, 'Phase4ABox')
        for source, dest in files:
            # Publish complete files only. link never overwrites a racing user edit.
            os.link(source, dest)


if __name__ == '__main__':
    main()
