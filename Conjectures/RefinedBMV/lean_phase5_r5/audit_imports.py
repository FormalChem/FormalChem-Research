#!/usr/bin/env python3
"""Use a reclaimable, read-only Mathlib mapping for the frozen declaration audits."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

source = Path(__file__).resolve().parent
mathlib = Path(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib").resolve()
with TemporaryDirectory(dir=source, prefix=".audit-") as directory:
    cache = Path(directory,"Mathlib")
    cache.mkdir()
    subprocess.run(["rsync","-rt","--include=*/","--include=*.olean*","--include=*.ir*",
                    "--exclude=*",f"{mathlib}/",f"{cache}/"],check=True)
    files = [path for path in cache.rglob("*") if path.is_file()]
    print(f"[audit] private mapped imports={len(files)}",flush=True)
    for group in sys.argv[1:]:
        module,*decls = group.split()
        print("[audit]",module,*decls,flush=True)
        for path in files:
            with path.open("rb") as stream:
                os.fsync(stream.fileno())
                os.posix_fadvise(stream.fileno(),0,0,os.POSIX_FADV_DONTNEED)
        status = subprocess.call([str(source/"run_lean.sh"),"--audit",module,*decls],
                                env=dict(os.environ,R5_AUDIT_CACHE=str(cache)))
        if status:
            sys.exit(status)
