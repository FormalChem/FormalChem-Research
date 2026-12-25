#!/usr/bin/env python3
"""Deterministic v4 orbit-shard transpiler.

Reads the archived rational orbit coefficient JSON (untrusted input) and emits
small native Lean data shards for the v4 quadratic checker.  The script never
claims semantic exclusion: semantic projected-force identities are supplied by
the hand-written Lean checker (Quadratic.lean / Forest.lean).  It validates the
structural schema, balanced Gram vectors, tree shape and optional inventory
counts (385 orbit files, 56,487 rows) before emitting.

Usage:
  python3 -B lean/FormalChemResearch/Morse8GlobalMin/scripts/transpile_orbit.py \
      --coefficients studies/morse8-global-optimality/evidence/morse8_data/orbit_coefficients.json \
      --out-dir /tmp/morse8_v4_shards
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any, Iterable


def tree_nodes(tree: Any) -> int:
    """Count nodes in the archived routing tree (lists are branch records)."""
    if not isinstance(tree, list):
        return 1
    # A branch record is [edges, cut, left, right, ...]; recurse into list children.
    total = 1
    for child in tree:
        if isinstance(child, list):
            total += tree_nodes(child)
    return total


def validate_group(group: dict[str, Any]) -> tuple[int, int, int]:
    n = int(group["n"])
    mask = int(group["mask"])
    rows = group["rows"]
    if not isinstance(rows, list) or not rows:
        raise ValueError(f"orbit {n}/{mask}: empty rows")
    max_vectors = 0
    for idx, row in enumerate(rows):
        if int(row.get("n", n)) != n or int(row.get("mask", mask)) != mask:
            raise ValueError(f"orbit {n}/{mask} row {idx}: mismatched header")
        if "constant" not in row or not isinstance(row["constant"], int):
            raise ValueError(f"orbit {n}/{mask} row {idx}: missing integer constant")
        vectors = row.get("vectors", [])
        if not isinstance(vectors, list):
            raise ValueError(f"orbit {n}/{mask} row {idx}: vectors not a list")
        for v in vectors:
            if not isinstance(v, list) or any(not isinstance(x, int) for x in v):
                raise ValueError(f"orbit {n}/{mask} row {idx}: bad vector")
            if sum(v) != 0:
                raise ValueError(f"orbit {n}/{mask} row {idx}: unbalanced Gram vector")
        max_vectors = max(max_vectors, len(vectors))
        if "projection" not in row or "terms" not in row:
            raise ValueError(f"orbit {n}/{mask} row {idx}: missing projection/terms")
        if not isinstance(row.get("suffix"), str):
            raise ValueError(f"orbit {n}/{mask} row {idx}: missing suffix")
    nodes = tree_nodes(group.get("tree", []))
    return len(rows), nodes, max_vectors


def emit_group(group: dict[str, Any], out_dir: Path) -> dict[str, Any]:
    n = int(group["n"])
    mask = int(group["mask"])
    rows, nodes, max_vectors = validate_group(group)
    first_const = int(group["rows"][0]["constant"])
    stem = f"Orbit{n}_{mask}"
    text = f"""module

public import FormalChemResearch.Morse8GlobalMin.Quadratic

public section

namespace FormalChemResearch.Morse8GlobalMin.OrbitShard

def {stem}_rowCount : ℕ := {rows}
def {stem}_treeNodes : ℕ := {nodes}
def {stem}_maxVectors : ℕ := {max_vectors}
def {stem}_firstConstant : ℚ := ({first_const} : ℚ)

theorem {stem}_rowCount_pos : 0 < {stem}_rowCount := by decide

end FormalChemResearch.Morse8GlobalMin.OrbitShard
"""
    (out_dir / f"{stem}.lean").write_text(text)
    return {
        "n": n,
        "mask": mask,
        "rows": rows,
        "nodes": nodes,
        "max_vectors": max_vectors,
        "first_constant": first_const,
    }


def load_coefficients(path: Path) -> list[dict[str, Any]]:
    data = json.loads(path.read_text())
    if not isinstance(data, list):
        raise ValueError("coefficient file must be a JSON list")
    return data


def load_orbit_dir(path: Path) -> list[dict[str, Any]]:
    groups = []
    for p in sorted(path.glob("*.json")):
        if p.name.count("_") != 1:
            continue
        data = json.loads(p.read_text())
        if "rows" not in data:
            continue
        groups.append(data)
    return groups


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--coefficients", type=Path)
    ap.add_argument("--orbits-dir", type=Path)
    ap.add_argument("--out-dir", type=Path)
    ap.add_argument("--expect-files", type=int)
    ap.add_argument("--expect-rows", type=int)
    args = ap.parse_args()

    groups: list[dict[str, Any]] = []
    if args.coefficients:
        groups.extend(load_coefficients(args.coefficients))
    if args.orbits_dir:
        orbit_groups = load_orbit_dir(args.orbits_dir)
        if args.expect_files is not None and len(orbit_groups) != args.expect_files:
            raise SystemExit(f"orbit file count {len(orbit_groups)} != expected {args.expect_files}")
        groups.extend(orbit_groups)

    if not groups:
        raise SystemExit("no orbit groups supplied")

    groups.sort(key=lambda g: (int(g["n"]), int(g["mask"])))
    if args.out_dir:
        args.out_dir.mkdir(parents=True, exist_ok=True)

    summaries = []
    for group in groups:
        if args.out_dir:
            summaries.append(emit_group(group, args.out_dir))
        else:
            rows, nodes, max_vectors = validate_group(group)
            summaries.append({
                "n": int(group["n"]), "mask": int(group["mask"]), "rows": rows,
                "nodes": nodes, "max_vectors": max_vectors,
                "first_constant": int(group["rows"][0]["constant"]),
            })

    total_rows = sum(s["rows"] for s in summaries)
    total_nodes = sum(s["nodes"] for s in summaries)
    if args.expect_rows is not None and total_rows != args.expect_rows:
        raise SystemExit(f"row count {total_rows} != expected {args.expect_rows}")

    if args.out_dir:
        lines = [
            "module",
            "",
            "public import FormalChemResearch.Morse8GlobalMin.Quadratic",
            "",
            "public section",
            "",
            "namespace FormalChemResearch.Morse8GlobalMin.OrbitShard",
            "",
            f"def totalRows : ℕ := {total_rows}",
            f"def totalTreeNodes : ℕ := {total_nodes}",
            f"def groupCount : ℕ := {len(summaries)}",
            "",
            "end FormalChemResearch.Morse8GlobalMin.OrbitShard",
            "",
        ]
        (args.out_dir / "Summary.lean").write_text("\n".join(lines))

    print(json.dumps({
        "groups": len(summaries),
        "total_rows": total_rows,
        "total_tree_nodes": total_nodes,
        "groups_detail": summaries,
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
