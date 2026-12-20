#!/usr/bin/env bash
# Unified static hygiene check, optional clean rebuild, and Lean-Environment
# transitive axiom audit for all production modules of LJCrystallization.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
SRC_DIR="$ROOT_DIR/lean/Conjectures/LJCrystallization/Lean"
PREFIX=Conjectures.LJCrystallization.Lean
LIB_DIR="$ROOT_DIR/.lake/build/lib/lean"
OLEAN_DIR="$LIB_DIR/${PREFIX//.//}"
export LEAN_NUM_THREADS=2

usage() {
  echo "Usage: ${0##*/} [--rebuild | --rebuild-stage4 | -h | --help]"
  echo "Default: audit all registered compiled modules via Lean Environment .thmInfo enumeration."
  echo "--rebuild: recompile all registered modules from source with -DwarningAsError=true."
  echo "--rebuild-stage4: recompile only Stage 4, then audit all registered modules."
}

REBUILD=none
if (( $# > 1 )); then usage >&2; exit 2; fi
case "${1:-}" in
  '') ;;
  -h|--help) usage; exit 0 ;;
  --rebuild) REBUILD=all ;;
  --rebuild-stage4) REBUILD=stage4 ;;
  *) usage >&2; exit 2 ;;
esac
# Dependency-ordered production modules (benchmark LJKernelIVBench is excluded by design).
MODULES=(
  LJBochnerKernel
  LJMod36AtomicCert
  LJ1DExactZeroGap
  LJ2DExplicitCertSoundness
  LJ2DAnalyticBridgeAndUniqueness
  LJKernelIV
  LJA2ThetaPoisson
  LJPeriodicUniquenessBridge
  LJSineBarrier
  LJMod36Spectral
  LJEwaldConstants
  LJEwaldData
  LJEwaldSpectral
  LJMod36Operators
  LJMod36PoissonDeriv
  LJMod36RawPoissonBridge
  LJOperatorWitnessData
  LJOperatorNumericCert
  LJBoxCerts.Common
  LJBoxCerts.CollapsedData
  LJBoxCerts.Shard0
  LJBoxCerts.Shard1
  LJBoxCerts.Shard2
  LJBoxCerts.Shard3
  LJBoxCerts.Shard4
  LJBoxCerts.Shard5
  LJBoxCerts.Shard6
  FinalUnconditionalTheorem
)
STAGE4_MODULES=(
  LJStage4Defs
  LJFiniteExcessAndPacking
  LJLocalRigidityAndVacancy
  LJEmpiricalPalmConvergence
  FinalStage4CrystallizationTheorem
)
MODULES+=("${STAGE4_MODULES[@]}")

mkdir -p "$OLEAN_DIR"

echo "=== [1/4] Static hygiene check (forbidden tokens across registered modules) ==="
FORBIDDEN_RE='\b(sorry|admit|axiom|native_decide|ofReduceBool|implemented_by|extern|megatheorem|unsafe|opaque)\b'
for m in "${MODULES[@]}"; do
  rel="${m//.//}.lean"
  src="$SRC_DIR/$rel"
  test -f "$src" || { echo "FAIL: missing source $src" >&2; exit 1; }
  if grep -nE "$FORBIDDEN_RE" "$src"; then
    echo "FAIL: forbidden token detected in $src!" >&2
    exit 1
  fi
  if grep -nE '^[[:space:]]*((public|meta|private|all)[[:space:]]+)*import[[:space:]]+.*\bLJKernelIVBench\b' "$src"; then
    echo "FAIL: benchmark import in $src!" >&2
    exit 1
  fi
done
echo "PASS: zero forbidden tokens and zero benchmark imports across ${#MODULES[@]} modules"

cd "$ROOT_DIR"
lake_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$LIB_DIR:$lake_path"
FLAGS=(-j 2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
TMP_DIR="$(mktemp -d "$OLEAN_DIR/verify.XXXXXXXX")"
trap 'rm -rf -- "$TMP_DIR"' EXIT

compile_module() {
  lean "${FLAGS[@]}" -R "$ROOT_DIR/lean" -o "$2" "$1"
}

if [[ "$REBUILD" != none ]]; then
  if [[ "$REBUILD" == stage4 ]]; then
    rebuild_modules=("${STAGE4_MODULES[@]}")
  else
    rebuild_modules=("${MODULES[@]}")
  fi
  echo "=== [2/4] Rebuilding ${#rebuild_modules[@]} Lean modules with ${FLAGS[*]} ==="
  for m in "${rebuild_modules[@]}"; do
    rel="${m//.//}"
    src="$SRC_DIR/$rel.lean"
    out="$OLEAN_DIR/$rel.olean"
    log="$OLEAN_DIR/$rel.build.log"
    mkdir -p "$(dirname "$log")"
    echo "Building $m ..."
    compile_module "$src" "$out" > "$log" 2>&1 || { tail -n 30 "$log" >&2; exit 1; }
    echo "  OK: $m"
  done
fi
echo "=== [2/4] Checking compiled .olean artifacts ==="
for m in "${MODULES[@]}"; do
  rel="${m//.//}"
  out="$OLEAN_DIR/$rel.olean"
  test -f "$out" || { echo "Missing $out (run with --rebuild)" >&2; exit 1; }
  echo "  FOUND: $rel.olean ($(stat -c%s "$out") bytes)"
done

echo "=== [2b/4] Source and direct dependency consistency ==="
declare -A seen=()
dep_skews=0
for m in "${MODULES[@]}"; do
  rel="${m//.//}"
  src="$SRC_DIR/$rel.lean"
  out="$OLEAN_DIR/$rel.olean"
  # Each local import must already have been checked, even if an unregistered
  # module has a compiled artifact in the search path.
  awk '$1 == "import" {for (i=2; i<=NF && $i !~ /^(--|\/-)/; ++i) print $i}' \
    "$src" > "$TMP_DIR/imports"
  while read -r dep; do
    [[ "$dep" == "$PREFIX".* ]] || continue
    dep="${dep#"$PREFIX".}"
    dep_rel="${dep//.//}"
    if [[ ! -v "seen[$dep]" ]]; then
      echo "FAIL: unregistered or out-of-order local import $m -> $dep" >&2
      exit 1
    fi
    if [[ ! "$out" -nt "$OLEAN_DIR/$dep_rel.olean" ]]; then
      echo "FAIL: $m.olean is not newer than $dep.olean" >&2
      dep_skews=$((dep_skews + 1))
    fi
  done < "$TMP_DIR/imports"
  if [[ "$src" -nt "$out" ]]; then
    # A generator can rewrite an unchanged source. Compare every byte of a
    # separate strict build, leaving all installed artifacts and mtimes intact.
    tmp_out="$TMP_DIR/$rel.olean"
    mkdir -p "$(dirname "$tmp_out")"
    if compile_module "$src" "$tmp_out" && cmp -s "$tmp_out" "$out"; then
      echo "  VERIFIED_IDENTICAL_OLEAN: $m"
    else
      echo "FAIL: $m does not reproduce its installed .olean" >&2
      dep_skews=$((dep_skews + 1))
    fi
  elif [[ ! "$out" -nt "$src" ]]; then
    echo "FAIL: $m.olean is not newer than its source" >&2
    dep_skews=$((dep_skews + 1))
  fi
  seen[$m]=1
done
echo "dep_skews = $dep_skews"
(( dep_skews == 0 )) || exit 1

echo "=== [3/4] Lean Environment transitive axiom audit ==="

# Import each module separately so independently generated equation lemmas
# with identical names are checked in their own defining environments.
TOTAL=0
DEFS=0
OTHER=0
DATA_COUNT=0
for m in "${MODULES[@]}"; do
  rel="${m//.//}"
  audit_log="$OLEAN_DIR/$rel.verify-axioms.log"
  {
    printf 'import %s.%s\n' "$PREFIX" "$m"
    cat <<'LEAN'
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let some mod ← IO.getEnv "LJ_AUDIT_MODULE" | throwError "missing module"
  let some idx := env.getModuleIdx? mod.toName | throwError "module not found: {mod}"
  for info in env.header.moduleData[idx.toNat]!.constants do
    let n := info.name
    if isPrivateName n || n.isInternal then continue
    unless env.getModuleIdxFor? n == some idx do
      throwError "unexpected origin for {mod}: {n}"
    let kind := match info with
      | .thmInfo _ => "ENV_THM"
      | .defnInfo _ => "ENV_DEF"
      | _ => "ENV_OTHER"
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{mod}: {n} depends on forbidden axiom {ax}"
    IO.println s!"{kind} {mod} {n} {axs.toList}"
LEAN
  } > "$TMP_DIR/Enum.lean"
  LJ_AUDIT_MODULE="$PREFIX.$m" lean "${FLAGS[@]}" "$TMP_DIR/Enum.lean" > "$audit_log" 2>&1 || {
    tail -n 30 "$audit_log" >&2
    exit 1
  }
  read -r count defs other < <(awk '
    $1 == "ENV_THM" {t++}
    $1 == "ENV_DEF" {d++}
    $1 == "ENV_OTHER" {o++}
    END {print t+0,d+0,o+0}' "$audit_log")
  if [[ "$m" == LJOperatorWitnessData ]]; then
    DATA_COUNT=$defs
    (( DATA_COUNT > 0 )) || { echo "FAIL: no witness definitions" >&2; exit 1; }
  elif (( count == 0 )); then
    echo "FAIL: Lean Environment enumerated 0 public theorems for $m" >&2
    exit 1
  fi
  echo "  PASS: $m ($count public theorems, $defs definitions, $other other declarations)"
  TOTAL=$((TOTAL + count))
  DEFS=$((DEFS + defs))
  OTHER=$((OTHER + other))
done

echo "=== [4/4] Exact unconditional theorem signatures ==="
signature_log="$OLEAN_DIR/FinalUnconditionalTheorem.signatures.log"
cat > "$TMP_DIR/Signatures.lean" <<'LEAN'
import Conjectures.LJCrystallization.Lean.FinalUnconditionalTheorem
import Conjectures.LJCrystallization.Lean.FinalStage4CrystallizationTheorem

open LJBochnerKernel LJ2DAnalyticBridgeAndUniqueness
open LJMod36Operators (Blocks Solves f_LJ fhat_LJ)
open LJMod36PoissonDeriv (aStar ℓ)
open LJMod36Spectral (Node)
open LJEwaldConstants (CposVal CnegVal)

example :
    ∃ z : Blocks,
      Solves CposVal CnegVal z ∧
      MeasureTheory.Integrable (fhat_LJ CposVal CnegVal z) ∧
      (∀ ξ : Point2, 0 ≤ fhat_LJ CposVal CnegVal z ξ) ∧
      (∀ u : Point2, f_LJ CposVal CnegVal z u =
        ∫ ξ : Point2, fhat_LJ CposVal CnegVal z ξ * Real.cos (2 * Real.pi * inner ℝ u ξ)) ∧
      (∀ x : Point2, x ≠ 0 → f_LJ CposVal CnegVal z (ℓ⁻¹ • x) ≤ ljPotential ‖x‖) ∧
      (∀ x : Point2, x ≠ 0 → (∀ n : Node, ‖x‖ ^ 2 ≠ (n.val : ℝ) * aStar ^ 2) →
        f_LJ CposVal CnegVal z (ℓ⁻¹ • x) < ljPotential ‖x‖) ∧
      -(1 / 2 : ℝ) * f_LJ CposVal CnegVal z 0 = e_tri Z_A2_6 Z_A2_12 :=
  @FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate

example :
    (∀ {N : ℕ} (X : Fin N → Point2), 1 ≤ N → Function.Injective X →
      e_tri Z_A2_6 Z_A2_12 ≤ ljEnergy X / (N : ℝ)) ∧
    Filter.Tendsto
      (fun N : ℕ => sInf {e : ℝ | ∃ X : Fin N → Point2, Function.Injective X ∧
        e = ljEnergy X / (N : ℝ)})
      Filter.atTop (nhds (e_tri Z_A2_6 Z_A2_12)) :=
  @FinalUnconditionalTheorem.lj2d_unconditional_exact_crystallization

example : ∀ {M : ℕ} (C : PeriodicConfiguration M), C.energy = e_tri Z_A2_6 Z_A2_12 →
    ∃ T : Point2 → Point2, Isometry T ∧ C.sites = T '' a2Set aStar :=
  @FinalUnconditionalTheorem.lj2d_unconditional_periodic_global_uniqueness

open Filter LJStage4
open scoped Classical Topology

example : ∀ {R₀ δ : ℝ}, 0 < R₀ → 0 < δ →
    ∃ c > 0, ∀ {N : ℕ} (X : Fin N → Point2), Function.Injective X → 1 ≤ N →
      ((badPairs X R₀ δ).card : ℝ) ≤
        (2 * (N : ℝ) / c) * (ljEnergy X / (N : ℝ) - e_tri Z_A2_6 Z_A2_12) :=
  @FinalStage4CrystallizationTheorem.lj2d_unconditional_pair_excess_concentration

example : ∀ (X : ∀ N : ℕ, Fin N → Point2), (∀ N, Function.Injective (X N)) →
    Tendsto (fun N => ljEnergy (X N) / (N : ℝ)) atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)) →
    ∀ {R₀ δ : ℝ}, 0 < R₀ → 0 < δ →
      Tendsto (fun N => ((badPairs (X N) R₀ δ).card : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  @FinalStage4CrystallizationTheorem.lj2d_unconditional_pair_excess_tendsto_zero

example : ∀ (X : ∀ N : ℕ, Fin N → Point2), (∀ N, Function.Injective (X N)) →
    Tendsto (fun N => ljEnergy (X N) / (N : ℝ)) atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)) →
    ∀ R : ℝ, 0 < R → (∀ p : ℤ × ℤ, ‖a2Pt p‖ ≠ R) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N => (((Finset.univ : Finset (Fin N)).filter
        (fun i => HasNonShellBijection (X N) R ε i)).card : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
  @FinalStage4CrystallizationTheorem.lj2d_unconditional_local_crystallization_nonshell

example : ∀ (X : ∀ N : ℕ, Fin N → Point2), (∀ N, Function.Injective (X N)) →
    Tendsto (fun N => ljEnergy (X N) / (N : ℝ)) atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)) →
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < aStar / 4 →
      Tendsto (fun N => (((Finset.univ : Finset (Fin N)).filter
        (fun i => HasCollarBijection (X N) R ε i)).card : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
  @FinalStage4CrystallizationTheorem.lj2d_unconditional_local_crystallization_collar

example : ∀ (X : ∀ N : ℕ, Fin N → Point2), (∀ N, Function.Injective (X N)) →
    Tendsto (fun N => ljEnergy (X N) / (N : ℝ)) atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)) →
    ∀ {m : ℕ} {φ : Fin m → Point2 → ℝ} {F : (Fin m → ℝ) → ℝ},
      (∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k)) →
      Continuous F → (∃ M, ∀ u, |F u| ≤ M) →
      (∀ Q : Point2 ≃ₗᵢ[ℝ] Point2,
        F (latticeSum φ Q) = F (latticeSum φ (LinearIsometryEquiv.refl ℝ Point2))) →
      Tendsto (fun N => (∑ i : Fin N,
        F (localSum (X N) φ i (LinearIsometryEquiv.refl ℝ Point2))) / (N : ℝ))
        atTop (𝓝 (F (latticeSum φ (LinearIsometryEquiv.refl ℝ Point2)))) :=
  @FinalStage4CrystallizationTheorem.lj2d_unconditional_palm_o2_invariant

example : ∀ (X : ∀ N : ℕ, Fin N → Point2), (∀ N, Function.Injective (X N)) →
    Tendsto (fun N => ljEnergy (X N) / (N : ℝ)) atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)) →
    ∀ {m : ℕ} {φ : Fin m → Point2 → ℝ} {F : (Fin m → ℝ) → ℝ},
      (∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k)) →
      Continuous F → (∃ M, ∀ u, |F u| ≤ M) →
      Tendsto (fun N => (∑ i : Fin N, (2 * Real.pi)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), F (localSum (X N) φ i (rot2D θ)))) / (N : ℝ))
        atTop (𝓝 ((2 * Real.pi)⁻¹ *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), F (latticeSum φ (rot2D θ))))) :=
  @FinalStage4CrystallizationTheorem.lj2d_unconditional_palm_so2_averaged

example : ∀ {m : ℕ} {φ : Fin m → Point2 → ℝ} {F : (Fin m → ℝ) → ℝ},
    (∀ k, Continuous (φ k) ∧ HasCompactSupport (φ k)) → Continuous F →
    ((2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), F (latticeSum φ (rot2D θ))) +
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        F (latticeSum φ (reflX.trans (rot2D θ))))) / 2 =
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), F (latticeSum φ (rot2D θ))) :=
  @FinalStage4CrystallizationTheorem.lj2d_lattice_palm_so2_eq_o2
LEAN
lean "${FLAGS[@]}" "$TMP_DIR/Signatures.lean" > "$signature_log" 2>&1 || {
  cat "$signature_log" >&2
  exit 1
}
echo "PASS: all 10 exact signatures (3 Stage 3, 7 Stage 4, no extra hypotheses)" | tee -a "$signature_log"
echo "ALL PASS: ${#MODULES[@]} modules, $TOTAL Lean-Environment public theorems, $DEFS definitions ($DATA_COUNT witness definitions), $OTHER other declarations (standard 3 axioms only), dep_skews = $dep_skews, exact signatures PASS"
