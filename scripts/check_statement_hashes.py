#!/usr/bin/env python3
"""Verify the statement-lock SHA-256 hashes for FormalChem-Research.

The lock file ``registry/statement_hashes.json`` maps each registered statement
file (relative to the repository root) to its expected SHA-256 digest. This
checker recomputes every digest and compares it byte-for-byte, so a reader can
confirm that the exact statement sources reviewed by the semantic audit are the
ones present in this checkout.

Usage (from the repository root, or any directory):

    python3 -B scripts/check_statement_hashes.py

Exit status is 0 when every locked file is present and matches, and 1 otherwise.
The checker is read-only and uses only the Python standard library.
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
    print(f"{passed}/{total} statement hashes matched")
    if failures:
        print(f"FAILED: {len(failures)} file(s) did not match the statement lock", file=sys.stderr)
        return 1
    print(f"All statement-lock digests verified against {manifest.name}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
