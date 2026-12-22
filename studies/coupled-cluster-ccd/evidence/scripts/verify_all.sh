#!/usr/bin/env bash
# Reproducible Lean 4.36.0 verification & complete environment-level transitive axiom audit
# for all 33 Conjectures.CoupledCluster.Stage10Closure modules.
# Zero modifications to lakefile.toml, lean-toolchain, lake-manifest.json, FormalChem/, Papers/, or vendor/.
#
# Usage:
#   ./studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh              # build stale/missing + full audit
#   ./studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh --rebuild    # force rebuild all 33 modules + full audit
#   ./studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh --audit-only # verify fresh oleans + full audit
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd -P)
cd "$repo_root"

MODE="incremental"
for arg in "$@"; do
  case "$arg" in
    --rebuild) MODE="rebuild" ;;
    --audit-only) MODE="audit-only" ;;
    *) echo "Unknown argument: $arg" >&2; exit 2 ;;
  esac
done

export LEAN_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
VERIFY_JOBS=${VERIFY_JOBS:-1}

src="lean/Conjectures/CoupledCluster/Stage10Closure"
out=".lake/build/lib/lean/Conjectures/CoupledCluster/Stage10Closure"
mkdir -p "$out/Prerequisites"

# Topological order of the CCD paper modules, including Prerequisites.
modules=(
  Prerequisites.CCResolventDegree
  QuarticCCSDBifurcation
  WedgeCoordinates
  Prerequisites.CCGlobalCIAndExcess
  Prerequisites.CCInfiniteFamiliesAndPfaffian
  Prerequisites.CCIntervalNorm
  WedgeMinors
  Prerequisites.CCZ412NilpotentOrbitsA
  Prerequisites.CCZ511SmoothAndToys
  TrivectorFrame
  WedgeLowRank
  Prerequisites.CCZ412NilpotentOrbitsB
  Prerequisites.CCZ511NonEquidimAndPfaffian
  TrivectorReduction
  Prerequisites.CCZ412NilpotentOrbits
  SupportContraction
  Prerequisites.CCZ412CompleteIntersection
  Z411SupportClosure
  Prerequisites.CCZ412CoordBridge
  Prerequisites.CCZ412KrullTools
  Prerequisites.CCZ412NullconeCerts
  Prerequisites.CCGeneralCCDBreakdown
  Prerequisites.CCZ412AGReduction
  CCDProjection
  Prerequisites.CCZ412CasimirInvariants
  Prerequisites.CCZ412OrbitDimension
  Prerequisites.CCZ412E7Lie
  Prerequisites.CCZ412TwoPremiseReduction
  Prerequisites.CCZ412GradedJM
  Prerequisites.CCZ412ChevalleySlice
  Prerequisites.CCZ412NullconeCore
  Prerequisites.CCZ412NullconeClassification
  CCGeneralClassificationComplete
)

echo "=== [1/3] Checking 1-to-1 module coverage & forbidden tokens across ${#modules[@]} Lean sources ==="
python3 -B - "$src" "${modules[@]}" <<'PY'
import re, sys
from pathlib import Path

src = Path(sys.argv[1])
expected = sys.argv[2:]
actual = sorted(".".join(p.relative_to(src).with_suffix("").parts) for p in src.rglob("*.lean"))
if sorted(expected) != actual:
    missing_from_list = sorted(set(actual) - set(expected))
    missing_from_disk = sorted(set(expected) - set(actual))
    print(f"[FAIL] Module list mismatch! on-disk-only={missing_from_list} list-only={missing_from_disk}", file=sys.stderr)
    sys.exit(1)

pattern = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|opaque|ofReduceBool|trustCompiler|extern|partial)\b"
    r"|\bdecide\s+\+native\b"
)
hits = []
for mod in expected:
    path = src / f"{mod.replace('.', '/')}.lean"
    text = path.read_text(encoding="utf-8")
    for m in pattern.finditer(text):
        line_no = text.count("\n", 0, m.start()) + 1
        snippet = m.group(0).replace("\n", "\\n")
        hits.append(f"{path}:{line_no}: {snippet}")
if hits:
    for h in hits:
        print(h, file=sys.stderr)
    print("[FAIL] Forbidden token found in Lean sources.", file=sys.stderr)
    sys.exit(1)
print(f"PASS: {len(expected)}/{len(expected)} Lean files covered; zero forbidden tokens.")
PY

echo "=== [2/3] Checking/building all ${#modules[@]} Conjectures.CoupledCluster.Stage10Closure modules (mode=$MODE, jobs=$VERIFY_JOBS, -DwarningAsError=true) ==="
python3 -B - "$MODE" "$VERIFY_JOBS" "$src" "$out" "${modules[@]}" <<'PY'
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path

mode = sys.argv[1]
jobs = min(6, max(1, int(sys.argv[2])))
src = Path(sys.argv[3])
out = Path(sys.argv[4])
modules = sys.argv[5:]
mod_set = set(modules)


def source(m):
    return src / f"{m.replace('.', '/')}.lean"


def obj(m):
    return out / f"{m.replace('.', '/')}.olean"


deps = {}
for m in modules:
    text = source(m).read_text(encoding="utf-8")
    imports = re.findall(r"^\s*import\s+Conjectures\.CoupledCluster\.Stage10Closure\.([A-Za-z0-9_.]+)", text, re.M)
    deps[m] = sorted(set(imports) & mod_set)

# Validate topological ordering of modules list
seen = set()
for m in modules:
    for d in deps[m]:
        if d not in seen:
            print(f"[FAIL] Topological order violation: {m} imports {d} which appears later.", file=sys.stderr)
            sys.exit(1)
    seen.add(m)

# Determine which modules need building (propagating staleness downstream)
need_build = {}
for m in modules:
    lean_f = source(m)
    olean_f = obj(m)
    if mode == "rebuild":
        need_build[m] = True
    elif not olean_f.exists():
        need_build[m] = True
    elif lean_f.stat().st_mtime > olean_f.stat().st_mtime:
        need_build[m] = True
    elif any(need_build[d] or obj(d).stat().st_mtime > olean_f.stat().st_mtime for d in deps[m]):
        need_build[m] = True
    else:
        need_build[m] = False

if mode == "audit-only":
    stale = [m for m in modules if need_build[m]]
    if stale:
        print(f"[FAIL] Missing or stale oleans under --audit-only: {stale}", file=sys.stderr)
        sys.exit(1)
    for m in modules:
        print(f"--- Fresh olean OK: Conjectures.CoupledCluster.Stage10Closure.{m} ---", flush=True)
    sys.exit(0)

def build_one(m):
    t0 = time.time()
    cmd = [
        "lean", "-j", "2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
        "-DwarningAsError=true", "-R", "lean",
        "-o", str(obj(m)),
        str(source(m)),
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    return m, r.returncode, time.time() - t0, r.stdout, r.stderr

done = set()
pending = []
for m in modules:
    if not need_build[m]:
        print(f"--- Fresh olean OK: Conjectures.CoupledCluster.Stage10Closure.{m} ---", flush=True)
        done.add(m)
    else:
        pending.append(m)

running = {}
failed = []
with ThreadPoolExecutor(max_workers=jobs) as ex:
    while pending or running:
        ready = [m for m in pending if all(d in done for d in deps[m])]
        while ready and len(running) < jobs:
            m = ready.pop(0)
            pending.remove(m)
            print(f"--- Building Conjectures.CoupledCluster.Stage10Closure.{m} ---", flush=True)
            running[ex.submit(build_one, m)] = m
        if not running:
            print(f"[FAIL] Dependency deadlock on {pending}", file=sys.stderr)
            sys.exit(1)
        finished, _ = wait(running.keys(), return_when=FIRST_COMPLETED)
        for fut in finished:
            running.pop(fut)
            m, rc, dt, stdout, stderr = fut.result()
            if stdout:
                sys.stdout.write(stdout)
                sys.stdout.flush()
            if stderr:
                sys.stderr.write(stderr)
                sys.stderr.flush()
            if rc != 0:
                print(f"[FAIL] Conjectures.CoupledCluster.Stage10Closure.{m} failed with exit {rc} ({dt:.1f}s)", file=sys.stderr, flush=True)
                failed.append(m)
            else:
                done.add(m)
                print(f"--- Built OK: Conjectures.CoupledCluster.Stage10Closure.{m} ({dt:.1f}s) [{len(done)}/{len(modules)}] ---", flush=True)
        if failed:
            sys.exit(1)
PY

echo "=== [3/3] Complete Lean-environment axiom audit across ALL ${#modules[@]} modules ==="
python3 -B - "$src" "${modules[@]}" <<'PY'
import re, subprocess, sys, tempfile
from pathlib import Path

src = Path(sys.argv[1])
modules = sys.argv[2:]

# Count source-level public theorem/lemma declarations for reporting alongside full env audit
pub_counts = {}
for mod in modules:
    text = (src / f"{mod.replace('.', '/')}.lean").read_text(encoding="utf-8")
    # Strip nested Lean block comments before counting source declarations.
    while "/-" in text:
        text, removed = re.subn(r"/-(?:(?!/-|-/).)*-/", " ", text, flags=re.S)
        if not removed:
            break
    pub_counts[mod] = len(re.findall(r"^[ \t]*(?:@\[[^\]\n]+\][ \t]*)*(?:theorem|lemma)\s+", text, re.M))

imports = "\n".join(f"import Conjectures.CoupledCluster.Stage10Closure.{m}" for m in modules)
mod_list = ", ".join(f"`Conjectures.CoupledCluster.Stage10Closure.{m}" for m in modules)

audit_src = f"""{imports}
import Lean

open Lean

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

#eval show MetaM Unit from do
  let env ← getEnv
  let targets : List Name := [{mod_list}]
  let mut observed : NameSet := {{}}
  let mut totalConsts : Nat := 0
  let mut totalThms : Nat := 0
  let mut violations : Nat := 0
  for modName in targets do
    match env.getModuleIdx? modName with
    | none =>
      IO.eprintln s!"[FAIL] Module not loaded in environment: {{modName}}"
      violations := violations + 1
    | some idx =>
      let mdata := env.header.moduleData[idx.toNat]!
      let mut mConsts : Nat := 0
      let mut mThms : Nat := 0
      let mut mBad : Nat := 0
      for cname in mdata.constNames do
        mConsts := mConsts + 1
        match env.find? cname with
        | none =>
          throwError m!"[FAIL] Constant listed in {{modName}} missing from environment: {{cname}}"
        | some cinfo =>
          match cinfo with
          | .axiomInfo _ =>
            IO.eprintln s!"[FAIL] Forbidden axiom declaration in {{modName}}: {{cname}}"
            mBad := mBad + 1
          | .opaqueInfo _ =>
            IO.eprintln s!"[FAIL] Forbidden opaque declaration in {{modName}}: {{cname}}"
            mBad := mBad + 1
          | _ =>
            let isThm := match cinfo with | .thmInfo _ => true | _ => false
            if isThm then mThms := mThms + 1
            let axs := (← Lean.collectAxioms cname).toList
            for ax in axs do observed := observed.insert ax
            let bad := axs.filter (fun a => !allowedAxioms.contains a)
            if !bad.isEmpty then
              IO.eprintln s!"[FAIL] Non-standard axioms in {{modName}}.{{cname}}: {{bad}}"
              mBad := mBad + 1
      IO.println s!"PASS: {{modName}} | env_consts={{mConsts}} | env_theorems={{mThms}} | violations={{mBad}}"
      totalConsts := totalConsts + mConsts
      totalThms := totalThms + mThms
      violations := violations + mBad
  IO.println s!"AXIOMS: {{observed.toArray.qsort Name.lt}}"
  IO.println s!"SUMMARY: modules={{targets.length}} env_consts={{totalConsts}} env_theorems={{totalThms}} violations={{violations}}"
  if violations > 0 then
    throwError m!"Axiom audit failed with {{violations}} violation(s)."
"""

with tempfile.TemporaryDirectory(dir=".lake", prefix="cc_audit_") as tmpdir:
    audit_file = Path(tmpdir) / "AuditAll.lean"
    audit_file.write_text(audit_src, encoding="utf-8")
    proc = subprocess.run(
        ["lean", "-j", "2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DwarningAsError=true", "-R", ".", str(audit_file)],
        text=True,
        capture_output=True,
    )
    if proc.stdout:
        sys.stdout.write(proc.stdout)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    if proc.returncode != 0:
        sys.exit(proc.returncode)

total_pub = sum(pub_counts.values())
print("--- Source-level public theorem/lemma counts ---")
for mod in modules:
    print(f"  Conjectures.CoupledCluster.Stage10Closure.{mod}: {pub_counts[mod]} public theorems/lemmas")
print(f"=== ALL Conjectures.CoupledCluster.Stage10Closure LEAN CHECKS PASSED: {len(modules)} modules, {total_pub} public theorems/lemmas ===")
PY
