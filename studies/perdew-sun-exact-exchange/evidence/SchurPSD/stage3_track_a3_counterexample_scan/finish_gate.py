"""DEPRECATED legacy helper (partial 5-N log parser).

Formal verification must use verify_gate.py. This script refuses to run by
default so it cannot overwrite the formal verify_gate_G.json artifact.
"""
import json, re, sys
from pathlib import Path
import a3core as core

if "--allow-deprecated-partial" not in sys.argv:
    sys.stderr.write(
        "ERROR: finish_gate.py is deprecated and only parses legacy partial logs.\n"
        "Use verify_gate.py for the formal 10-N verification gate.\n"
        "(Pass --allow-deprecated-partial only to write verify_gate_G.deprecated_partial.json.)\n"
    )
    sys.exit(2)

OUT=Path(__file__).resolve().parent
txt=(OUT/"gate_run.log").read_text()
pat=re.compile(r"N=\s*(\d+)\s+(\S+)\s*: X\(cf\)=([0-9.e+-]+) X\(ind\)=(\S+) rel=(\S+) \| I spread=(\S+) \| ratio=([0-9.]+)")
rep=[]
for line in txt.splitlines():
    m=pat.search(line)
    if m:
        rep.append(dict(N=int(m.group(1)), family=m.group(2), X_closed=float(m.group(3)),
                        X_independent=float(m.group(4)), X_rel_diff=float(m.group(5)),
                        I_spread=float(m.group(6)), ratio=float(m.group(7)),
                        cube_test=float(core.cube_test(float(m.group(7)))),
                        exceeds_C1=bool(float(m.group(7))>core.C_1_PLAN),
                        exceeds_CPS=bool(core.exceeds_ps(float(m.group(7))))))
p1=json.loads((OUT/"part1_results.json").read_text())
summary=dict(gate="triple_check", part2_report=rep,
             part1=dict(C1=p1["C1"], droplet=p1["droplet"], max_overlap=p1["max_overlap"],
                        max_fractional=p1["max_fractional"], exceeds_C1=p1["exceeds_C1"],
                        exceeds_CPS=p1["exceeds_CPS"]),
             flagged_counterexamples=[e for e in rep if e["exceeds_CPS"]],
             partial=True,
             note=("DEPRECATED legacy partial log parse; formal gate is verify_gate.py"))
(OUT/"verify_gate_G.deprecated_partial.json").write_text(json.dumps(summary,indent=2,allow_nan=False)+"\n")
print("entries:",len(rep),"flagged:",len(summary["flagged_counterexamples"]))
