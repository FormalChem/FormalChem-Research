"""Stage a source-only closure and compile it with single-threaded Lean children."""
import concurrent.futures as futures
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PREFIX = 'FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.'
REPLAY = 'FormalChemResearch.LJ8GlobalMin.Replay.'
FLAGS = ['-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-DwarningAsError=true']
IMPORT = re.compile(r'^(?:public )?import\s+([\w.]+)', re.M)


def file_of(root, module):
    return root.joinpath(*module.split('.')).with_suffix('.lean')


def stage_base(root, *, include_assembly=True):
    for name in ('lakefile.toml', 'lean-toolchain'):
        shutil.copyfile(HERE / name, root / name)
    deps = {}

    def visit(name):
        if name in deps:
            return
        src = file_of(ROOT / 'lean', name)
        path = file_of(root, name)
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, path)
        deps[name] = {m for m in IMPORT.findall(path.read_text())
                      if m.startswith(('FormalChemResearch.LJ8GlobalMin.', 'FormalChemResearch.Common.'))}
        for m in deps[name]:
            visit(m)

    for name in IMPORT.findall((HERE / 'CompactReplay.lean').read_text()):
        visit(name)
    if include_assembly:
        visit(PREFIX + 'Assembly')
        # Stage the v4 Bridge/LJ9 layer used by the combined unconditional entry
        # in Replay/Unconditional.lean.in.
        visit('FormalChemResearch.LJ8GlobalMin.Bridge')
        visit('FormalChemResearch.LJ8GlobalMin.LJ9')
    return deps


class Builder:
    def __init__(self, root, packages, jobs):
        self.root = root.resolve()
        self.jobs = jobs
        self.lib = self.root / '.lake/build/lib/lean'
        self.lib.mkdir(parents=True, exist_ok=True)
        self.logs = self.root / 'logs'
        self.logs.mkdir(exist_ok=True)
        packages = packages.resolve(strict=True)
        if not (packages / 'mathlib/.lake/build/lib/lean/Mathlib.olean').exists():
            raise ValueError('prebuilt mathlib required')
        paths = [self.lib, *sorted(packages.glob('*/.lake/build/lib/lean'))]
        self.env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
                        CUDA_VISIBLE_DEVICES='', LEAN_NUM_THREADS='1',
                        ELAN_TOOLCHAIN=(HERE / 'lean-toolchain').read_text().strip())
        self.lean = str(Path.home() / '.elan/bin/lean')
        self.version = subprocess.check_output([self.lean, '--version'], env=self.env, text=True).strip()
        if 'version 4.36.0,' not in self.version:
            raise RuntimeError(self.version)
        print(self.version, flush=True)

    def compile(self, name):
        path = file_of(self.root, name)
        obj = file_of(self.lib, name).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = [self.lean, *FLAGS, '-R', str(self.root), '-o', str(obj), str(path)]
        log = self.logs / f'{name}.log'
        start = time.monotonic()
        with log.open('wb') as f:
            pid = os.posix_spawn(self.lean, cmd, self.env, file_actions=[
                (os.POSIX_SPAWN_DUP2, f.fileno(), fd) for fd in (1, 2)])
            _, status, usage = os.wait4(pid, 0)
        row = dict(module=name, exit=os.waitstatus_to_exitcode(status), wall_s=time.monotonic()-start,
                   cpu_s=usage.ru_utime+usage.ru_stime, peak_KiB=usage.ru_maxrss,
                   olean_bytes=obj.stat().st_size if obj.exists() else 0)
        print(json.dumps(row), flush=True)
        if status or not row['olean_bytes'] or re.search(r'\b(?:warning|error)(?:\([^)]*\))?:', log.read_text()):
            raise RuntimeError(f'{log}\n{log.read_text()[:1500]}')
        return row

    def build(self, dependencies, priority=None, limit=None):
        jobs = min(self.jobs, limit or self.jobs)
        pending = dependencies.copy()
        running = {}
        done = {}
        with futures.ThreadPoolExecutor(jobs) as pool:
            while pending or running:
                ready = sorted((m for m, deps in pending.items() if deps <= done.keys()), key=priority)
                for m in ready[:jobs-len(running)]:
                    running[pool.submit(self.compile, m)] = m
                    del pending[m]
                if not running:
                    raise RuntimeError(f'unresolved dependencies: {list(pending)[:5]}')
                for f in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                    row = f.result()
                    done[running.pop(f)] = row
                    with (self.root / 'metrics.jsonl').open('a') as out:
                        print(json.dumps(row), file=out)
        return done
