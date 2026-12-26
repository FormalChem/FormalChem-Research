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


def tree_stats(tree: Any) -> tuple[int, int]:
    """Return (branches, leaves) for an archived routing tree.

    A branch is a four-field record ``[edges, cut, left, right]``; leaves are
    suffix strings or localized-cell dictionaries.  The edge list and bounds
    lists are payload, not child nodes.
    """
    if (isinstance(tree, list) and len(tree) == 4
            and isinstance(tree[2], (list, str, dict))
            and isinstance(tree[3], (list, str, dict))):
        b1, l1 = tree_stats(tree[2])
        b2, l2 = tree_stats(tree[3])
        return 1 + b1 + b2, l1 + l2
    return 0, 1


def tree_nodes(tree: Any) -> int:
    branches, leaves = tree_stats(tree)
    return branches + leaves


def validate_group(group: dict[str, Any]) -> tuple[int, int, int, int]:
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
    branches, leaves = tree_stats(group.get("tree", []))
    return len(rows), branches, leaves, max_vectors


def emit_group(group: dict[str, Any], out_dir: Path) -> dict[str, Any]:
    n = int(group["n"])
    mask = int(group["mask"])
    rows, branches, leaves, max_vectors = validate_group(group)
    nodes = branches + leaves
    first_const = int(group["rows"][0]["constant"])
    stem = f"Orbit{n}_{mask}"
    text = f"""module

public import FormalChemResearch.Morse8GlobalMin.Quadratic

public section

namespace FormalChemResearch.Morse8GlobalMin.OrbitShard

def {stem}_rowCount : ℕ := {rows}
def {stem}_branches : ℕ := {branches}
def {stem}_leaves : ℕ := {leaves}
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
        "branches": branches,
        "leaves": leaves,
        "nodes": nodes,
        "max_vectors": max_vectors,
        "first_constant": first_const,
    }


def load_coefficients(path: Path) -> tuple[list[dict[str, Any]], int]:
    """Return (orbit_groups, projection_group_count).

    ``orbit_coefficients.json`` contains 18 orbit groups (with ``rows``);
    ``projection_coefficients.json`` contains 45 in-tree projection groups
    (without ``rows``) and is counted separately, not misread as orbit data.
    """
    data = json.loads(path.read_text())
    if not isinstance(data, list):
        raise ValueError("coefficient file must be a JSON list")
    orbit = [g for g in data if isinstance(g, dict) and "rows" in g]
    projection = len(data) - len(orbit)
    return orbit, projection


def load_orbit_dir(path: Path) -> tuple[list[dict[str, Any]], int, int]:
    """Load top-level orbit JSON files, expanding chunked groups.

    Returns ``(groups, top_files, chunk_files)``.  In the archived layout the
    top-level orbit files (40) and the per-group chunk files (345) together
    make 385 files; the 45 in-tree projection groups are a separate family.
    """
    groups = []
    top_files = sorted(p for p in path.glob("*.json") if p.is_file())
    chunk_files = sorted(p for p in path.rglob("*.json") if p.is_file() and p.parent != path)
    for p in top_files:
        if p.name.count("_") != 1:
            continue
        data = json.loads(p.read_text())
        if "parts" in data:
            rows = []
            for i in range(int(data["parts"])):
                rows.extend(json.loads((p.with_suffix("") / f"{i}.json").read_text()))
            data["rows"] = rows
        if "rows" not in data:
            continue
        groups.append(data)
    return groups, len(top_files), len(chunk_files)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--coefficients", type=Path)
    ap.add_argument("--orbits-dir", type=Path)
    ap.add_argument("--out-dir", type=Path)
    ap.add_argument("--expect-files", type=int)
    ap.add_argument("--expect-rows", type=int)
    args = ap.parse_args()

    groups: list[dict[str, Any]] = []
    projection_groups = 0
    coeff_orbit_groups = 0
    archive_orbit_groups = 0
    top_files = chunk_files = 0
    if args.coefficients:
        coeff, proj_count = load_coefficients(args.coefficients)
        projection_groups += proj_count
        coeff_orbit_groups += len(coeff)
        groups.extend(coeff)
    if args.orbits_dir:
        loaded, top_files, chunk_files = load_orbit_dir(args.orbits_dir)
        archive_orbit_groups = len(loaded)
        if args.expect_files is not None and top_files + chunk_files != args.expect_files:
            raise SystemExit(f"orbit file count {top_files}+{chunk_files} != expected {args.expect_files}")
        groups.extend(loaded)
    orbit_groups = coeff_orbit_groups + archive_orbit_groups

    if not groups and projection_groups == 0:
        raise SystemExit("no orbit or projection groups supplied")

    groups.sort(key=lambda g: (int(g["n"]), int(g["mask"])))
    if args.out_dir:
        args.out_dir.mkdir(parents=True, exist_ok=True)

    summaries = []
    for group in groups:
        if args.out_dir:
            summaries.append(emit_group(group, args.out_dir))
        else:
            rows, branches, leaves, max_vectors = validate_group(group)
            summaries.append({
                "n": int(group["n"]), "mask": int(group["mask"]), "rows": rows,
                "branches": branches, "leaves": leaves, "nodes": branches + leaves,
                "max_vectors": max_vectors,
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
        "projection_groups": projection_groups,
        "orbit_groups": orbit_groups,
        "coeff_orbit_groups": coeff_orbit_groups,
        "archive_orbit_groups": archive_orbit_groups,
        "orbit_top_files": top_files,
        "orbit_chunk_files": chunk_files,
        "orbit_total_files": top_files + chunk_files,
        "total_rows": total_rows,
        "total_tree_nodes": total_nodes,
        "groups_detail": summaries,
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
