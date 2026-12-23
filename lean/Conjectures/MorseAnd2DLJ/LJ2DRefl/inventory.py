"""Stream archive counts by proof path. Never load a solver or change the input."""
from collections import Counter, defaultdict
from pathlib import Path
import gzip
import json
import sys


def inventory(root, per_file=False):
    counts = defaultdict(Counter)
    archives = json.loads((root / "manifest.json").read_text())["archives"]
    for name in sorted(archives):
        path = root / name
        if path.name == "level.json":
            level = json.loads(path.read_text())
            count = counts[name if per_file else "level"]
            count["files"] += 1
            for raw in level["separation"]["certificates"]:
                entry = json.loads(raw)
                count[entry["kind"]] += 1
                count["cells"] += entry.get("cells", 0)
            continue
        with gzip.open(path, "rt") as source:
            header = json.loads(next(source))
            kind = header["archive"]["kind"]
            if kind == "exclusion":
                kind = {"json": "ordinary"}.get(path.name.split(".")[1], path.name.split(".")[1])
            count = counts[name if per_file else kind]
            count["files"] += 1
            for row in map(json.loads, source):
                count["nodes"] += 1
                if row["node"]["kind"] == "split":
                    continue
                count["leaves"] += 1
                receipt = row.get("receipt", {})
                proof = row.get("certificate", receipt.get("proof"))
                if receipt:
                    count[receipt["closure"]] += 1
                    count[receipt.get("objective", "analytic")] += 1
                if not proof:
                    continue
                model = row.get("model", {})
                for cut in model.get("rank_cuts", []):
                    count["rank_" + cut["kind"]] += 1
                count["with_factors" if proof["factors"] else "without_factors"] += 1
                count["weights"] += sum(bool(v) for key in ("linear","equality")
                                        for _, v in proof[key])
                count["factor_entries"] += sum(bool(v) for block in proof["factors"]
                                               for vector in block for v in vector)
    return counts


if __name__ == "__main__":
    print(json.dumps(inventory(Path(sys.argv[1]), "--per-file" in sys.argv[2:]), indent=2))
