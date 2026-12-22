"""Linux-only Lean worker. No fallback when namespaces or mounts fail."""

import os
from pathlib import Path
import signal
import subprocess
import tempfile
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]
TOOLCHAIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0"
MEMORY = 12 * 1024**3


def precheck(workers):
    if not 1 <= workers <= 8:
        raise ValueError("Lean pool must have 1–8 slots")
    available = next(int(line.split()[1]) for line in Path("/proc/meminfo").read_text().splitlines()
                     if line.startswith("MemAvailable:"))
    if available < 128 * 1024**2:
        raise RuntimeError("MemAvailable below 128 GiB")


class Sandbox:
    """Only the output directory may be host-writable. Inputs are mounted anew per step."""

    def __init__(self, snapshot, slots, libraries=(), timeout=45):
        self.snapshot = Path(snapshot).resolve(strict=True)
        self.slots = Path(slots).resolve()
        self.libraries = [Path(p).resolve(strict=True) for p in libraries]
        if timeout not in (45, 60):
            raise ValueError("invalid Lean timeout")
        self.timeout = timeout

    def run(self, args, inputs, output=None, *, stdin="", deadline=None):
        precheck(1)
        cmd = [str(ROOT / "scripts/build_queue.sh"), "/usr/bin/prlimit",
               f"--as={MEMORY}:{MEMORY}", "--core=0:0", "--",
               "/usr/bin/bwrap", "--unshare-net", "--unshare-pid", "--unshare-ipc",
               "--die-with-parent", "--cap-drop", "ALL",
               "--ro-bind", "/usr", "/usr", "--symlink", "usr/bin", "/bin",
               "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64",
               "--ro-bind", str(TOOLCHAIN), "/lean",
               "--ro-bind", str(self.snapshot), "/snapshot",
               "--ro-bind", str(inputs), "/input",
               "--tmpfs", "/tmp", "--dev", "/dev", "--proc", "/proc"]
        paths = ["/input"]
        for i, path in enumerate(self.libraries):
            dest = f"/lib{i}_lean"
            cmd += ["--ro-bind", str(path), dest]
            paths.append(dest)
        if output is not None:
            cmd += ["--bind", str(output), "/out"]
        cmd += ["--remount-ro", "/", "--chdir", "/input", "--clearenv",
                "--setenv", "PATH", "/lean/bin:/usr/bin",
                "--setenv", "HOME", "/tmp", "--setenv", "LANG", "C.UTF-8",
                "--setenv", "LEAN_PATH", ":".join(paths),
                "--setenv", "LEAN_NUM_THREADS", "1", "--setenv", "CRNT_LEAN_THREADS", "1",
                "--setenv", "CUDA_VISIBLE_DEVICES", "", "--", *args]
        env = dict(PATH="/usr/bin:/bin", CRNT_LOCK_DIR=str(self.slots),
                   CRNT_BUILD_SLOTS="8", CRNT_LEAN_THREADS="1")
        timeout = self.timeout if deadline is None else min(self.timeout, deadline - monotonic())
        if timeout <= 0:
            raise TimeoutError("Lean deadline")
        with subprocess.Popen(cmd, env=env, start_new_session=True, text=True,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as process:
            try:
                stdout, stderr = process.communicate(stdin, timeout=timeout)
            except BaseException:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                raise
            if process.returncode and (stderr or not stdout):
                raise RuntimeError(f"worker failed ({process.returncode}): {stderr[:2000]}")
            return subprocess.CompletedProcess(args, process.returncode, stdout, stderr)

    def check(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = self.run(["/usr/bin/python3", "-I", "-c", r"""
import errno, glob, os, socket
assert not glob.glob('/dev/nvidia*') and not os.environ['CUDA_VISIBLE_DEVICES']
assert set(socket.if_nameindex()) == {(1, 'lo')}
with socket.socket() as s:
    assert s.connect_ex(('192.0.2.1', 443)) == errno.ENETUNREACH
for path in ['/snapshot', '/snapshot/.lake', '/lean', '/input']:
    assert os.statvfs(path).f_flag & os.ST_RDONLY
    try:
        os.open(path + '/.write-probe', os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    except OSError as e:
        assert e.errno == errno.EROFS
    else:
        raise RuntimeError(path + ' writable')
print('network=ENETUNREACH devices=none snapshot=.lake=toolchain=input=EROFS')
"""], tmp)
            result.check_returncode()
            return result.stdout.strip()
