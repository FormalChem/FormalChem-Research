"""Elaborate the algebraic reduction against the narrow import variant, all in tmp."""
import json
from lean_probe import BASE, HERE, run

prelude=(HERE/"Narrow.lean").read_text().split("open Matrix")[0]
inputs=[]
for name in ("Foundation", "ArakiLiebThirring", "Interfaces", "Schur", "Walk", "WalkBridge",
             "Quadratic", "Energy", "Unordered", "Series"):
    path=(BASE/"lean" if name in ("Foundation","ArakiLiebThirring") else HERE)/(name+".lean")
    source=path.read_text()
    if name=="Foundation":
        source=prelude+source.removeprefix("import Mathlib\n")
    inputs.append((name,source))
report=run(inputs,frozen=False)
if any(m["exit"] for m in report["modules"]):raise SystemExit(1)
(HERE/"bridge_probe.json").write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n")
for name in ("Walk", "Energy"):
    sample=dict(report,modules=[r for r in report["modules"] if r["name"]==name])
    (HERE/(name+".json")).write_text(json.dumps(sample,ensure_ascii=False,indent=2)+"\n")
