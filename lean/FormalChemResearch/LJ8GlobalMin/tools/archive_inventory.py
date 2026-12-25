#!/usr/bin/env python3
"""Deterministic LJ8 archive inventory checker / structural shard emitter.

Pure Python standard library; reads gzip/jsonl certificate files as untrusted
data.  It checks the public Zenodo v2 inventory (DOI 10.5281/zenodo.25583006)
against the 1,055 non-candidate masks embedded in
`lean/FormalChemResearch/LJ8GlobalMin/Graph.lean`, verifies tree connectivity
and node/leaf statistics, and can emit a structural (data-only) Lean shard for
a chosen mask describing the archive tree in the v4 `Checker` vocabulary.

Trust boundary: the emitted shard is *data*.  It is not a proof term; the v4
kernel checker (`Checker.checkLeaf`, `Checker.tree_excludes`) is the only
trusted checker.  The numeric transcription of scalar/Bernstein supports and
`gram` factors is not yet implemented in this script (see findings report).
"""
import argparse, gzip, json, re, sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GRAPH = ROOT / "Graph.lean"


def embedded_masks():
    text = GRAPH.read_text()
    m = re.search(r"def nonCandidateMasks : List ℕ := \[(.*?)\]", text, re.S)
    if not m:
        raise SystemExit("nonCandidateMasks not found in Graph.lean")
    return [int(x) for x in re.findall(r"\d+", m.group(1))]


def verify(archive: Path, emit_mask=None, outdir=None):
    census = json.loads((archive / "lj8_census.json").read_text())
    other = list(census["other"])
    masks = embedded_masks()
    checks = {
        "graph_list_len": len(masks),
        "archive_other_len": len(other),
        "graph_equals_archive_order": masks == other,
        "archive_set_equals_files": {p.name.split(".")[0] for p in (archive / "trees").glob("*.jsonl.gz")} == {str(x) for x in other},
        "candidate": census["candidate"],
        "candidate_not_in_other": census["candidate"] not in other,
    }
    totals = Counter()
    kinds = Counter()
    bad = []
    for mask in other:
        path = archive / "trees" / f"{mask}.jsonl.gz"
        with gzip.open(path, "rt") as f:
            hdr = json.loads(next(f))
            if hdr["mask"] != mask or hdr["archive"]["kind"] != "exclusion":
                bad.append((mask, "header"))
            if hdr["instance"]["n"] != 8 or hdr["instance"]["d"] != 3:
                bad.append((mask, "instance"))
            size = hdr["archive"]["node_count"]
            seen = set()
            kinds_here = Counter()
            for line in f:
                d = json.loads(line)
                if "node" not in d:
                    continue
                n = d["node"]
                nid = n["node_id"]
                if nid in seen:
                    bad.append((mask, "duplicate", nid))
                seen.add(nid)
                kinds_here[n["kind"]] += 1
                if n["kind"] == "split":
                    if len(n["children"]) != 2:
                        bad.append((mask, "children", nid))
            if len(seen) != size:
                bad.append((mask, "node_count", len(seen), size))
            totals["nodes"] += len(seen)
            totals["trees"] += 1
            kinds.update(kinds_here)
    report = dict(checks=checks, totals=dict(totals), kinds=dict(kinds), bad=bad[:20],
                  bad_count=len(bad))
    print(json.dumps(report, indent=2, sort_keys=True))
    if emit_mask is not None:
        if outdir is None:
            raise SystemExit("--outdir required with --emit-lean")
        emit_lean(archive, int(emit_mask), Path(outdir))
    return 0 if not bad and checks["graph_equals_archive_order"] else 1


def emit_lean(archive: Path, mask: int, outdir: Path):
    """Emit structural Lean data (not a proof) for one archive tree."""
    outdir.mkdir(parents=True, exist_ok=True)
    rows = []
    with gzip.open(archive / "trees" / f"{mask}.jsonl.gz", "rt") as f:
        hdr = json.loads(next(f))
        size = hdr["archive"]["node_count"]
        order = hdr["order"]
        for line in f:
            d = json.loads(line)
            if "node" in d:
                rows.append(d["node"])
    name = f"ArchiveTree{mask}"
    lines = [
        "module", "",
        f"/-! Structural data shard for archived LJ8 tree mask `{mask}` (untrusted data). -/", "",
        "@[expose] public section", "",
        "namespace FormalChemResearch.LJ8GlobalMin.ArchiveData", "",
        f"def {name}Order : List (Fin 28 × Fin 28) := " +
        ("[" + ", ".join(f"({i}, {j})" for i, j in order) + "]" if order else "[]"),
        f"def {name}NodeCount : Nat := {size}",
        f"def {name}Nodes : List (Nat × String × List Nat) := [",
    ]
    for n in rows:
        kind = n["kind"]
        children = n.get("children", [])
        lines.append(f"  ({n['node_id']}, \"{kind}\", {children}),")
    lines += ["]", "", "end FormalChemResearch.LJ8GlobalMin.ArchiveData", ""]
    path = outdir / f"ArchiveTree{mask}.lean"
    path.write_text("\n".join(lines))
    print(f"wrote {path}", file=sys.stderr)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("archive", type=Path)
    ap.add_argument("--emit-lean", type=int, default=None)
    ap.add_argument("--outdir", type=Path, default=None)
    a = ap.parse_args()
    sys.exit(verify(a.archive, a.emit_lean, a.outdir))
