"""Measure a temporary, minimal-import variant without editing the frozen modules."""
from pathlib import Path
from lean_probe import run, HERE, BASE, ROOT
import json

inputs=[]
prelude=(HERE/"Narrow.lean").read_text().split("open Matrix")[0]
for name in ("Foundation", "ArakiLiebThirring", "Interfaces"):
    source=((HERE if name=="Interfaces" else BASE/"lean")/(name+".lean")).read_text()
    if name=="Foundation":
        if not source.startswith("import Mathlib\n"):
            raise ValueError("unexpected import")
        source=prelude+source.removeprefix("import Mathlib\n")
    inputs.append((name,source))
report=run(inputs,frozen=False)
if any(m["exit"] for m in report["modules"]):
    raise SystemExit(1)
data=json.dumps(report,ensure_ascii=False,indent=2)
if any(p in data for p in (str(Path.home()), str(Path.home().resolve()), str(ROOT))):
    raise ValueError("unexpected path")
(HERE/"narrow_probe.json").write_text(data+"\n")
