#!/usr/bin/env bash
# Reproducible Lean 4.36.0 verification & complete environment-level transitive axiom audit
# for all 277 Conjectures.CoupledCluster modules.
# Zero modifications to lakefile.toml, lean-toolchain, lake-manifest.json, FormalChem/, Papers/, or vendor/.
#
# Usage:
#   ./studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh              # build stale/missing + full audit
#   ./studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh --rebuild    # force rebuild all 277 modules + full audit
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

src="lean/Conjectures/CoupledCluster"
out=".lake/build/lib/lean/Conjectures/CoupledCluster"
mkdir -p "$out"

# Single authoritative topologically sorted module list (99 Stage 1-8 + 178 Stage 9 = 277 modules).
modules=(
  CCMajorant
  CCResolventDegree
  CCFoldBifurcation
  CCModelInstances
  CCGlobalCIAndExcess
  CCGlobalTopology
  CCFullCCSDTopology
  CCInfiniteFamiliesAndPfaffian
  CCZ412NilpotentOrbitsA
  CCZ412NilpotentOrbitsB
  CCZ412NilpotentOrbits
  CCZ412CompleteIntersection
  CCZ511SmoothAndToys
  CCRegularHilbert
  CCGraphMultidegree
  CCIntervalNorm
  CCLocalTopologyAndBranches
  CCH4Integrals
  CCH4FirstPrinciples
  CCN2TensorCert
  CCBeH2N2TensorCert
  CCZ412CoordBridge
  CCZ511NonEquidimAndPfaffian
  CCH4PolyEnvelope
  CCH4ContinuousBranch
  CCBeH2ActiveBridge
  CCBeH2CoupledClosure
  CCN2ActiveBridge
  CCZ412KrullTools
  CCZ412AGReduction
  CCZ511SupportAndP3
  CCZ412OrbitDimension
  CCZ412CasimirInvariants
  CCZ412TwoPremiseReduction
  CCBeH2Integrals
  CCBeH2IntegralEnvelopes
  CCBeH2MixedERI1
  CCBeH2MixedERI2
  CCBeH2MixedERI3
  CCBeH2MixedERI4
  CCBeH2MixedERI5
  CCBeH2MixedERI6
  CCBeH2MixedERI7
  CCBeH2MixedERI8
  CCBeH2AllERIs
  CCBeH2RHFCore
  CCBeH2RHFTaylor
  CCBeH2RHFCoreRadii
  CCBeH2RHFCoreRadii1
  CCBeH2RHFCoreRadii2
  CCBeH2RHFCoreRadii3
  CCBeH2RHFCoreRadii4
  CCBeH2RHFRadii1
  CCBeH2RHFRadii2
  CCBeH2RHFRadii3
  CCBeH2RHFRadii4
  CCBeH2RHFRadii5
  CCBeH2RHFRadii6
  CCBeH2RHFRadii7
  CCBeH2RHFRadii8
  CCBeH2RHFRadii9
  CCBeH2RHFRadii10
  CCBeH2RHFReference
  CCBeH2RHFInnerModel
  CCBeH2RHFInner
  CCBeH2RHFContraction
  CCBeH2RHFJacobianModel
  CCBeH2RHFDifferential
  CCBeH2RHFJacobian
  CCBeH2RHFJacobian1
  CCBeH2RHFJacobian2
  CCBeH2RHFJacobian3
  CCBeH2RHFJacobian4
  CCBeH2RHFJacobian5
  CCBeH2RHFJacobian6
  CCBeH2RHFJacobian7
  CCBeH2RHFPatch
  CCBeH2RHFPatch1
  CCBeH2RHFPatch2
  CCBeH2RHFPatch3
  CCBeH2RHFPatch4
  CCBeH2RHFDefect
  CCBeH2RHFBranch
  CCBeH2ActiveMOEnvelopesData
  CCBeH2ActiveMOEnvelopesG1
  CCBeH2ActiveMOEnvelopesG2
  CCBeH2ActiveMOEnvelopesG3
  CCBeH2ActiveMOEnvelopesH
  CCBeH2ActiveMOEnvelopes
  CCBeH2ContinuousBranchTensor
  CCBeH2ContinuousBranchModel
  CCBeH2ContinuousBranchBridge
  CCBeH2ContinuousBranchSound
  CCBeH2ContinuousBranchTaylor
  CCBeH2ContinuousBranchChecks1
  CCBeH2ContinuousBranchChecks2
  CCBeH2ContinuousBranchChecks3
  CCBeH2ContinuousBranch
  CCZ511CharZeroAndDualIncidence
  CCGeneralCCDBreakdown
  CCN2ERIData
  CCN2ERI0
  CCN2ERI1
  CCN2ERI2
  CCN2ERI3
  CCN2ERI4
  CCN2ERI5
  CCN2ERI6
  CCN2Integrals
  CCN2AllERIs
  CCN2RHFBranchInputs
  CCN2RHFBranchAO0
  CCN2RHFBranchAO1
  CCN2RHFBranchAO10
  CCN2RHFBranchAO11
  CCN2RHFBranchAO12
  CCN2RHFBranchAO13
  CCN2RHFBranchAO2
  CCN2RHFBranchAO3
  CCN2RHFBranchAO4
  CCN2RHFBranchAO5
  CCN2RHFBranchAO6
  CCN2RHFBranchAO7
  CCN2RHFBranchAO8
  CCN2RHFBranchAO9
  CCN2RHFBranchBank
  CCN2RHFBranchCore
  CCN2RHFBranchInv
  CCN2RHFBranchTransform
  CCN2RHFBranchData
  CCN2RHFBranchChecks
  CCN2ActiveMOEnvelopesData
  CCN2RHFBranchBounds00
  CCN2RHFBranchBounds01
  CCN2RHFBranchBounds10
  CCN2RHFBranchBounds11
  CCN2RHFBranchIsolation
  CCN2RHFBranchOrth0
  CCN2RHFBranchOrth1
  CCN2RHFBranchOrth10
  CCN2RHFBranchOrth2
  CCN2RHFBranchOrth3
  CCN2RHFBranchOrth4
  CCN2RHFBranchOrth5
  CCN2RHFBranchOrth6
  CCN2RHFBranchOrth7
  CCN2RHFBranchOrth8
  CCN2RHFBranchOrth9
  CCN2RHFBranchOrth
  CCN2RHFBranchReal
  CCN2RHFBranchCayley
  CCN2RHFBranchDensity
  CCN2RHFBranchLocal
  CCN2RHFBranchCharts
  CCN2RHFBranchModels
  CCN2RHFBranchOverlap
  CCN2RHFBranchGlue
  CCRealSlaterCondonBridge
  CCN2ActiveMOEnvelopesModel
  CCN2ActiveMOEnvelopesG0
  CCN2ActiveMOEnvelopesG1
  CCN2ActiveMOEnvelopesG2
  CCN2ActiveMOEnvelopesH0
  CCN2ActiveMOEnvelopesH1
  CCN2ActiveMOEnvelopesChecks
  CCN2ActiveMOEnvelopesPoint
  CCN2ActiveMOEnvelopesSymmetry
  CCN2ContinuousBranchModel
  CCN2ContinuousBranchBasis
  CCN2ContinuousBranchActions
  CCN2ContinuousBranchBounds
  CCN2ContinuousBranchData0
  CCN2ContinuousBranchData1
  CCN2ContinuousBranchData2
  CCN2ContinuousBranchData3
  CCN2ContinuousBranchData4
  CCN2ContinuousBranchData5
  CCN2ContinuousBranchData6
  CCN2ContinuousBranchInputs
  CCN2ContinuousBranchCharts
  CCN2ContinuousBranchKantorovich
  CCN2ContinuousBranchLinear0
  CCN2ContinuousBranchLinear1
  CCN2ContinuousBranchLinear2
  CCN2ContinuousBranchBasisProof
  CCN2ContinuousBranchPacked
  CCN2ContinuousBranchChecks1
  CCN2ContinuousBranchChecks10
  CCN2ContinuousBranchChecks11
  CCN2ContinuousBranchChecks13
  CCN2ContinuousBranchChecks14
  CCN2ContinuousBranchChecks16
  CCN2ContinuousBranchChecks17
  CCN2ContinuousBranchChecks19
  CCN2ContinuousBranchChecks2
  CCN2ContinuousBranchChecks20
  CCN2ContinuousBranchChecks22
  CCN2ContinuousBranchChecks23
  CCN2ContinuousBranchChecks25
  CCN2ContinuousBranchChecks26
  CCN2ContinuousBranchChecks28
  CCN2ContinuousBranchChecks29
  CCN2ContinuousBranchChecks31
  CCN2ContinuousBranchChecks32
  CCN2ContinuousBranchChecks34
  CCN2ContinuousBranchChecks35
  CCN2ContinuousBranchChecks37
  CCN2ContinuousBranchChecks38
  CCN2ContinuousBranchChecks4
  CCN2ContinuousBranchChecks40
  CCN2ContinuousBranchChecks41
  CCN2ContinuousBranchChecks43
  CCN2ContinuousBranchChecks44
  CCN2ContinuousBranchChecks46
  CCN2ContinuousBranchChecks47
  CCN2ContinuousBranchChecks49
  CCN2ContinuousBranchChecks5
  CCN2ContinuousBranchChecks50
  CCN2ContinuousBranchChecks52
  CCN2ContinuousBranchChecks53
  CCN2ContinuousBranchChecks55
  CCN2ContinuousBranchChecks56
  CCN2ContinuousBranchChecks58
  CCN2ContinuousBranchChecks59
  CCN2ContinuousBranchChecks61
  CCN2ContinuousBranchChecks62
  CCN2ContinuousBranchChecks7
  CCN2ContinuousBranchChecks8
  CCN2ContinuousBranchGram
  CCN2ContinuousBranchMoves
  CCN2ContinuousBranchActionProof
  CCN2ContinuousBranchExpansion
  CCN2ContinuousBranchIdentities
  CCN2ContinuousBranchAlgebra
  CCN2ContinuousBranchNorm
  CCN2ContinuousBranchProjection
  CCN2ContinuousBranchChecks12
  CCN2ContinuousBranchChecks15
  CCN2ContinuousBranchChecks18
  CCN2ContinuousBranchChecks21
  CCN2ContinuousBranchChecks24
  CCN2ContinuousBranchChecks27
  CCN2ContinuousBranchChecks3
  CCN2ContinuousBranchChecks30
  CCN2ContinuousBranchChecks33
  CCN2ContinuousBranchChecks36
  CCN2ContinuousBranchChecks39
  CCN2ContinuousBranchChecks42
  CCN2ContinuousBranchChecks45
  CCN2ContinuousBranchChecks48
  CCN2ContinuousBranchChecks51
  CCN2ContinuousBranchChecks54
  CCN2ContinuousBranchChecks57
  CCN2ContinuousBranchChecks6
  CCN2ContinuousBranchChecks60
  CCN2ContinuousBranchChecks63
  CCN2ContinuousBranchChecks9
  CCN2ContinuousBranchReal
  CCN2ContinuousBranchSound
  CCN2ContinuousBranchTaylor
  CCN2ContinuousBranchGeometry
  CCN2ContinuousBranchBank
  CCN2RHFBranchLevels
  CCN2RHFBranchGap
  CCN2RHFBranchGap0
  CCN2RHFBranchGap1
  CCN2RHFBranch
  CCN2ActiveMOEnvelopes
  CCN2ContinuousBranchBridge
  CCN2ContinuousBranch
  CCZ412ChevalleySlice
  CCZ412E7Lie
  CCZ412GradedJM
  CCZ412NullconeCerts
  CCZ412NullconeCore
  CCZ412NullconeClassification
  CCZ511GlobalVariableKernel
)

echo "=== [1/3] Checking 1-to-1 module coverage & forbidden tokens across ${#modules[@]} Lean sources ==="
python3 -B - "$src" "${modules[@]}" <<'PY'
import re, sys
from pathlib import Path

src = Path(sys.argv[1])
expected = sys.argv[2:]
actual = sorted(p.stem for p in src.glob("*.lean"))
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
    path = src / f"{mod}.lean"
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

echo "=== [2/3] Checking/building all ${#modules[@]} Conjectures.CoupledCluster modules (mode=$MODE, jobs=$VERIFY_JOBS, -DwarningAsError=true) ==="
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

deps = {}
for m in modules:
    text = (src / f"{m}.lean").read_text(encoding="utf-8")
    deps[m] = sorted(d for d in set(re.findall(r"^\s*import\s+Conjectures\.CoupledCluster\.([A-Za-z0-9_]+)", text, re.M)) if d in mod_set)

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
    lean_f = src / f"{m}.lean"
    olean_f = out / f"{m}.olean"
    if mode == "rebuild":
        need_build[m] = True
    elif not olean_f.exists():
        need_build[m] = True
    elif lean_f.stat().st_mtime > olean_f.stat().st_mtime:
        need_build[m] = True
    elif any(need_build[d] or (out / f"{d}.olean").stat().st_mtime > olean_f.stat().st_mtime for d in deps[m]):
        need_build[m] = True
    else:
        need_build[m] = False

if mode == "audit-only":
    stale = [m for m in modules if need_build[m]]
    if stale:
        print(f"[FAIL] Missing or stale oleans under --audit-only: {stale}", file=sys.stderr)
        sys.exit(1)
    for m in modules:
        print(f"--- Fresh olean OK: Conjectures.CoupledCluster.{m} ---", flush=True)
    sys.exit(0)

def build_one(m):
    t0 = time.time()
    cmd = [
        "lean", "-j", "2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
        "-DwarningAsError=true", "-R", "lean",
        "-o", str(out / f"{m}.olean"),
        str(src / f"{m}.lean"),
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    return m, r.returncode, time.time() - t0, r.stdout, r.stderr

done = set()
pending = []
for m in modules:
    if not need_build[m]:
        print(f"--- Fresh olean OK: Conjectures.CoupledCluster.{m} ---", flush=True)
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
            print(f"--- Building Conjectures.CoupledCluster.{m} ---", flush=True)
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
                print(f"[FAIL] Conjectures.CoupledCluster.{m} failed with exit {rc} ({dt:.1f}s)", file=sys.stderr, flush=True)
                failed.append(m)
            else:
                done.add(m)
                print(f"--- Built OK: Conjectures.CoupledCluster.{m} ({dt:.1f}s) [{len(done)}/{len(modules)}] ---", flush=True)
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
    text = (src / f"{mod}.lean").read_text(encoding="utf-8")
    cnt = 0
    for raw in text.splitlines():
        line = raw.strip()
        if line.startswith("private ") or line.startswith("protected "):
            continue
        if re.match(r"^(?:@\[[^\]]+\]\s*)*(?:theorem|lemma)\s+[A-Za-z_][A-Za-z0-9_.'₀-₉]*(?:[\s:({\[⟨]|$)", line):
            cnt += 1
    pub_counts[mod] = cnt

imports = "\n".join(f"import Conjectures.CoupledCluster.{m}" for m in modules)
mod_list = ", ".join(f"`Conjectures.CoupledCluster.{m}" for m in modules)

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
    print(f"  Conjectures.CoupledCluster.{mod}: {pub_counts[mod]} public theorems/lemmas")
print(f"=== ALL Conjectures.CoupledCluster LEAN CHECKS PASSED: {len(modules)} modules, {total_pub} public theorems/lemmas ===")
PY
