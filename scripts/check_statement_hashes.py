#!/usr/bin/env python3
"""Check the byte-for-byte SHA-256 lock for the 19 v4 Main.lean entry points.

The existing lock covers the entry files themselves. Imported declarations
are checked separately by the build and the registered axiom audits.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
LOCK_FILE = SCRIPT_DIR.parent / "registry" / "statement_hashes.json"


def sha256_of(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=Path, default=LOCK_FILE)
    manifest = parser.parse_args().manifest
    if not manifest.is_file():
        print(f"error: lock file not found: {manifest}", file=sys.stderr)
        return 1

    with manifest.open(encoding="utf-8") as handle:
        lock = json.load(handle)

    if not isinstance(lock, dict) or not lock:
        print("error: statement_hashes.json must be a non-empty object", file=sys.stderr)
        return 1

    failures: list[str] = []
    checked = 0
    for rel_path in sorted(lock):
        expected = lock[rel_path]
        checked += 1
        target = REPO_ROOT / rel_path
        if not target.is_file():
            print(f"MISSING  {rel_path}")
            failures.append(rel_path)
            continue
        actual = sha256_of(target)
        if actual == expected:
            print(f"OK       {rel_path}")
        else:
            print(f"MISMATCH {rel_path}")
            print(f"           expected {expected}")
            print(f"           actual   {actual}")
            failures.append(rel_path)

    total = len(lock)
    passed = total - len(failures)
    print()
    print(f"{passed}/{total} entry-point hashes matched")
    if failures:
        print(f"FAILED: {len(failures)} file(s) did not match the entry-point lock", file=sys.stderr)
        return 1
    print(f"All entry-point digests verified against {manifest.name}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
