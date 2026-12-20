"""Audit the frozen bridge with reclaimable, byte-for-byte Mathlib imports."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    source = Path(__file__).resolve().parent
    base = source.parent.relative_to(Path.cwd())
    mathlib = Path(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib").resolve()
    with TemporaryDirectory(dir=source, prefix=".audit-") as directory:
        cache = Path(directory, "Mathlib")
        cache.mkdir()
        # As in the all-n driver, the private inodes keep the shared package
        # cache untouched when the audit scope reclaims its own clean pages.
        subprocess.run(["rsync", "-rt", "--include=*/", "--include=*.olean*",
                        "--include=*.ir*", "--exclude=*", f"{mathlib}/", f"{cache}/"],
                       check=True)
        files = [path for path in cache.rglob("*") if path.is_file()]
        print(f"[audit] private mapped imports={len(files)}", flush=True)
        for group in sys.argv[1:]:
            module, *decls = group.split()
            print(f"[audit] {module}", flush=True)
            for path in files:
                with path.open("rb") as stream:
                    os.fsync(stream.fileno())
                    os.posix_fadvise(stream.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
            with TemporaryDirectory(dir=directory) as tmp:
                cmd = ["systemd-run", "--user", "--scope", "-q",
                       "-p", "MemoryMax=7000M", "-p", "MemorySwapMax=0",
                       "-p", "MemoryHigh=4150M",
                       "python3", "-B", str(base / "lean_alln_finite/limit_rss.py"), "7200",
                       "bwrap", "--dev-bind", "/", "/", "--ro-bind", str(cache), str(mathlib),
                       "/usr/bin/time", "-f", f"{module} audit_wall_s=%e rss_KiB=%M exit=%x",
                       "./scripts/verify_axioms.sh", "--statement-module", "Phase5R3Spec",
                       module, *decls]
                status = subprocess.call(cmd, env=dict(os.environ, TMPDIR=tmp))
                if status:
                    return status
    return 0


if __name__ == "__main__":
    sys.exit(main())
