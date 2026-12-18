"""Audit the W4 library from existing build outputs. Run with python3 -B."""
from collections import defaultdict
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parents[1]
ROOT = BASE.parents[2]
LEAN_SRC_ROOT = ROOT / "lean"
LEAN = LEAN_SRC_ROOT / "Conjectures/UniversalIonization/Stage7/lean"
MODULE_ROOT = ".".join(LEAN.relative_to(LEAN_SRC_ROOT).parts) + "."
BUILD = ROOT / ".lake/build/lib/lean" / LEAN.relative_to(LEAN_SRC_ROOT)
ENV = dict(os.environ, LAKE_JOBS="4", LEAN_NUM_THREADS="4", PYTHONDONTWRITEBYTECODE="1",
           PATH=str(Path.home() / ".elan/bin") + ":" + os.environ["PATH"])
PROTOTYPES = {f"W4Ionization.LithiumDianion.Li5Fast{x}" for x in ("Core", "Sound", "Proto")}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool)\b")
DECL_KEYWORDS = re.compile(r"\b(unsafe|opaque|partial)\b")
NONCODE = re.compile(r'--[^\n]*|/-|"(?:[^"\\]|\\.)*"', re.S)
BLOCK_MARKER = re.compile(r"/-|-/")
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(?:all\s+)?" + re.escape(MODULE_ROOT) + r"(W4Ionization\.[\w.]+)", re.M)
HEADLINES = {
    "Universal.CeilingSharpBridge": ["variational_ceiling_sharp", "variational_ceiling_sharp_toReal"],
    "Universal.CertS445": ["beta3D_s445_ge", "fermion_ionization_s445_Z1_of_beta3D"],
    "Obstructions.NonPowerWeightReduction": ["nonPowerWeight_reduction", "nonPowerWeight_le_ceiling",
                                              "nonPowerWeight_le_certified_ceiling"],
    "Obstructions.CoreOuterNecessary": ["coreOuter_rpow_necessary"],
    "SecondPeriod.SpectralFramework": ["fluorine_exterior_lower"],
    "SecondPeriod.Main": ["fluorine_ionization_bound_le_12"],
    "RealHamiltonian.Lieb": ["real_lieb_bound"],
    "RealHamiltonian.Hydrogenic": ["real_hydrogenic_energy_eq"],
    "RealHamiltonian.HeliumBridge": ["real_helium_neutral_binds", "real_helium_ground_state_graph"],
    "HeliumDianion.He4Main": ["he_ionization_bound_le_three"],
    "HeliumSharp.HeliumSharpMain": ["helium_exact_Nc_eq_two"],
    "LithiumDianion.Li5Main": ["lithium_ionization_bound_le_four_of_tree_check"],
    "Unconditional.RealHe4Main": ["real_he_ionization_bound_le_three"],
    "Unconditional.RealLiGe6Main": ["real_li_ionization_bound_le_five"],
    "Unconditional.RealFluorineExterior": ["real_fluorine_exterior_form_lower"],
    "Unconditional.RealSecondPeriodMain": [
        "real_boron_ionization_bound_le_8",
        "real_carbon_ionization_bound_le_9",
        "real_nitrogen_ionization_bound_le_10",
        "real_oxygen_ionization_bound_le_11",
        "real_fluorine_ionization_bound_le_12",
        "real_neon_ionization_bound_le_14",
    ],
    "Unconditional.RealHPSMain": [
        "real_fermion_ionization_s445_Z1",
        "real_ionization_s445_nonbinding",
    ],
    "Unconditional.Li5PureMain": [
        "li5_geometry_pure_kernel",
        "lithium_ionization_bound_le_four_pure_kernel",
    ],
    "Unconditional.RealLiAnionTrial": ["real_li_anion_upper"],
    "Unconditional.RealLi5Main": ["real_li_ionization_bound_le_four"],
    "Unconditional.RealHeTempleMain": [
        "real_he_temple_lower",
        "real_he_22_upper",
        "real_he_ground_simple_and_close",
    ],
    "Unconditional.RealHeAngularWeight": ["real_he3_angular_weight_coercivity"],
    "Unconditional.RealHeConstrainedRadial": ["real_he3_constrained_radial_weight"],
    "Unconditional.RealHeProjectedMoments": ["real_he_projected_moments"],
    "Unconditional.RealAtomicStability": ["real_atomic_stability_Z73", "real_ground_kinetic_Z73"],
    "Unconditional.RealHPS7Calibrated": [
        "real_fermion_ionization_s445_v2",
        "real_ionization_s445_nonbinding_v2",
    ],
    "Unconditional.RealHPS7WaveSound": ["beta3D_s445_v2_ge", "beta3D_s445_v2_ge_toReal"],
    "Unconditional.RealHPS7VirialUniform": ["real_fermion_ionization_s445_virial"],
    "Unconditional.RealHPS7FiniteMain": [
        "real_ionization_bound_finite_table",
        "real_ionization_bound_Z73_le_97",
        "real_ionization_bound_Z118_le_148",
    ],
    "Unconditional.RealHe7Excited": ["real_he_excited_lower"],
    "Unconditional.RealHe7SpatialGap": ["real_he_spatial_gap"],
    "Unconditional.RealHe7Bound": ["real_he_ionization_bound_le_two"],
    "Unconditional.RealHe7Main": ["real_he_exact_Nc_eq_two"],
    "Unconditional.RealLi7Lower": ["real_li_three_lower"],
    "Unconditional.RealLi7Main": ["real_li_exact_Nc_eq_four"],
    "Unconditional.RealSublinearMain": ["real_asymptotic_neutrality_sublinear"],
}


def workspace():
    if not (ROOT / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        raise SystemExit("No built Mathlib workspace")
    return ROOT


def declaration_keywords(name, body):
    """Scan only code spans, keeping offsets relative to the original Lean source."""
    pos = 0
    while token := NONCODE.search(body, pos):
        yield from DECL_KEYWORDS.finditer(body, pos, token.start())
        pos = token.end()
        if token[0] == "/-":
            depth = 1
            while depth:
                marker = BLOCK_MARKER.search(body, pos)
                if marker is None:
                    raise SystemExit(f"{name}: unterminated block comment at offset {token.start()}")
                depth += 1 if marker[0] == "/-" else -1
                pos = marker.end()
    yield from DECL_KEYWORDS.finditer(body, pos)


def inventory():
    sources = {".".join(p.relative_to(LEAN).with_suffix("").parts): p
               for p in sorted(LEAN.rglob("*.lean"))}
    modules = dict(sources)
    for name in PROTOTYPES:
        sources[name] = LEAN.joinpath(*name.split(".")).with_suffix(".lean.in")
    if len(sources) != 488 or len(modules) != 485:
        raise SystemExit(f"Unexpected inventory: {len(sources)} sources, {len(modules)} main")
    errors = []
    times = {}
    for name in sorted(modules):
        obj = BUILD / Path(*name.split(".")).with_suffix(".olean")
        if obj.is_file():
            times[name] = obj.stat().st_mtime_ns
        else:
            errors.append(f"missing {name}")
    edges = 0
    for name, source in sources.items():
        body = source.read_text()
        for hit in FORBIDDEN.finditer(body):
            errors.append(f"{name}: forbidden {hit[0]} at offset {hit.start()}")
        for hit in declaration_keywords(name, body):
            errors.append(f"{name}: forbidden declaration keyword {hit[0]} at offset {hit.start()}")
        if name not in times:
            continue
        if times[name] <= source.stat().st_mtime_ns:
            errors.append(f"stale source: {name}")
        # Checking every direct edge also establishes freshness along every path.
        for dep in IMPORT.findall(body):
            edges += 1
            if dep not in times or times[dep] > times[name]:
                errors.append(f"missing or newer dependency: {name} <- {dep}")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"sources={len(sources)} forbidden_tokens=0 main_oleans={len(times)}/{len(modules)} "
          f"source_skews=0 local_edges={edges} dep_skews=0 forbidden_decl_keywords=0", flush=True)
    return times


# Assign identifiers using Lean Name equality, independently of pretty-printing.
PROBE = r"""
import Lean
#check W4Ionization.Universal.variational_ceiling_sharp
#check W4Ionization.Universal.variational_ceiling_sharp_toReal
#check W4Ionization.Obstructions.nonPowerWeight_reduction
#check W4Ionization.Obstructions.nonPowerWeight_le_ceiling
#check W4Ionization.Obstructions.nonPowerWeight_le_certified_ceiling
example :
    ∀ N : ℕ, 4 ≤ N →
      W4Ionization.RealHamiltonian.E 2 N = W4Ionization.RealHamiltonian.E 2 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 2 N :=
  W4Ionization.Unconditional.real_he_ionization_bound_le_three
example :
    ∀ N : ℕ, 6 ≤ N →
      W4Ionization.RealHamiltonian.E 3 N = W4Ionization.RealHamiltonian.E 3 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 3 N :=
  W4Ionization.Unconditional.real_li_ionization_bound_le_five
example :
    W4Ionization.Unconditional.ExteriorLower 9 (7/50) (-111239/1400) 13 :=
  W4Ionization.Unconditional.real_fluorine_exterior_form_lower
example :
    ∀ N : ℕ, 9 ≤ N →
      W4Ionization.RealHamiltonian.E 5 N = W4Ionization.RealHamiltonian.E 5 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 5 N :=
  W4Ionization.Unconditional.real_boron_ionization_bound_le_8
example :
    ∀ N : ℕ, 10 ≤ N →
      W4Ionization.RealHamiltonian.E 6 N = W4Ionization.RealHamiltonian.E 6 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 6 N :=
  W4Ionization.Unconditional.real_carbon_ionization_bound_le_9
example :
    ∀ N : ℕ, 11 ≤ N →
      W4Ionization.RealHamiltonian.E 7 N = W4Ionization.RealHamiltonian.E 7 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 7 N :=
  W4Ionization.Unconditional.real_nitrogen_ionization_bound_le_10
example :
    ∀ N : ℕ, 12 ≤ N →
      W4Ionization.RealHamiltonian.E 8 N = W4Ionization.RealHamiltonian.E 8 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 8 N :=
  W4Ionization.Unconditional.real_oxygen_ionization_bound_le_11
example :
    ∀ N : ℕ, 13 ≤ N →
      W4Ionization.RealHamiltonian.E 9 N = W4Ionization.RealHamiltonian.E 9 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 9 N :=
  W4Ionization.Unconditional.real_fluorine_ionization_bound_le_12
example :
    ∀ N : ℕ, 15 ≤ N →
      W4Ionization.RealHamiltonian.E 10 N = W4Ionization.RealHamiltonian.E 10 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 10 N :=
  W4Ionization.Unconditional.real_neon_ionization_bound_le_14
example :
    ∀ (Z N : ℕ), 1 ≤ Z →
      W4Ionization.RealHamiltonian.HasEigenLeThreshold Z N →
      (N : ℝ) < (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * (Z : ℝ) ^ ((1 : ℝ) / 3) :=
  W4Ionization.Unconditional.real_fermion_ionization_s445_Z1
example :
    ∀ (Z N : ℕ), 1 ≤ Z →
      (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * (Z : ℝ) ^ ((1 : ℝ) / 3) ≤ N →
      W4Ionization.RealHamiltonian.E Z N = W4Ionization.RealHamiltonian.E Z (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold Z N :=
  W4Ionization.Unconditional.real_ionization_s445_nonbinding
example :
    ∀ (r : W4Ionization.LithiumDianion.Index → ℝ),
      Monotone r → (∀ i, 0 ≤ r i) →
      W4Ionization.LithiumDianion.AngularFibreBound r (77 / 2) :=
  W4Ionization.Unconditional.li5_geometry_pure_kernel
example :
    ∀ (M : W4Ionization.LithiumDianion.LithiumSpectralModel) (N : ℕ), 5 ≤ N →
      M.E N = M.E (N - 1) ∧ ¬ M.HasEigenLeThreshold N :=
  W4Ionization.Unconditional.lithium_ionization_bound_le_four_pure_kernel

namespace W4Ionization.Unconditional
open OAI.CoulombAtom RealHamiltonian MeasureTheory Set
open scoped ContDiff InnerProductSpace

example :
    W4Ionization.RealHamiltonian.E 3 4 ≤ -(374851 / 50000 : ℝ) :=
  real_li_anion_upper
example :
    ∀ N : ℕ, 5 ≤ N →
      W4Ionization.RealHamiltonian.E 3 N = W4Ionization.RealHamiltonian.E 3 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 3 N :=
  real_li_ionization_bound_le_four
example :
    -(1451869 / 500000 : ℝ) ≤ W4Ionization.RealHamiltonian.E 2 2 :=
  real_he_temple_lower
example :
    W4Ionization.RealHamiltonian.E 2 2 ≤ -(2903723928250691 / 1000000000000000 : ℝ) :=
  real_he_22_upper
example :
    ∃ Φ : OAI.CoulombAtom.fermionGraph 2,
      ‖OAI.CoulombAtom.fermionGraphValue 2 Φ‖ ^ 2 = 1 ∧
      W4Ionization.Unconditional.WeakEigen 2 (W4Ionization.RealHamiltonian.E 2 2) Φ ∧
      (∀ G : OAI.CoulombAtom.fermionGraph 2,
        ⟪OAI.CoulombAtom.fermionGraphValue 2 Φ, OAI.CoulombAtom.fermionGraphValue 2 G⟫_ℂ = 0 →
        -(5 / 2 : ℝ) * ‖OAI.CoulombAtom.fermionGraphValue 2 G‖ ^ 2 ≤
          OAI.CoulombAtom.formEnergy 2 (OAI.CoulombAtom.graphFormVector G)) ∧
      ‖OAI.CoulombAtom.fermionGraphValue 2 Φ - W4Ionization.Unconditional.he22NormalizedValue‖ ≤ (3 / 500 : ℝ) :=
  real_he_ground_simple_and_close
example :
    ∀ u : RadialTestComplex,
      (∫ r in Ioi (0 : ℝ), ((r * Real.exp (-2 * r) : ℝ) : ℂ) * u.val r) = 0 →
      (25 / 6 : ℝ) * (∫ r in Ioi (0 : ℝ),
        HeliumSharp.radialPotential r * ‖u.val r‖ ^ 2) ≤
      ∫ r in Ioi (0 : ℝ), ‖deriv u.val r‖ ^ 2 :=
  real_he3_constrained_radial_weight
example :
    ∀ f : OAI.CoulombAtom.Space → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x : OAI.CoulombAtom.Space, (Real.exp (-2 * ‖x‖) : ℂ) * f x) = 0 →
      (1 / 200 : ℝ) * (∫ x : OAI.CoulombAtom.Space,
        ∑ a : Fin 3, ‖lineDeriv ℝ f x (OAI.CoulombAtom.spaceDirections a)‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x : OAI.CoulombAtom.Space,
        ∑ a : Fin 3, ‖lineDeriv ℝ f x (OAI.CoulombAtom.spaceDirections a)‖ ^ 2) -
      (33 / 16 : ℝ) * (∫ x : OAI.CoulombAtom.Space,
        (HeliumSharp.radialPotential ‖x‖ * ‖f x‖ ^ 2 +
         (1 / (20 * (Real.sqrt (‖x‖ ^ 2 + 2)) ^ 3)) * ‖(f x - f (-x)) / 2‖ ^ 2)) :=
  real_he3_angular_weight_coercivity
example :
    ∃ φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ,
      IsHeGroundSpatialSinglet φ ∧
      heProjectedOccupancy φ < (19 / 400 : ℝ) ∧
      heCrossProjectedR2 φ < (41 / 500 : ℝ) ∧
      heOneElectronR2 φ < (13 / 10 : ℝ) ∧
      heDipoleSq φ < (4 / 5 : ℝ) ∧
      heOddPolarizability φ < (4 : ℝ) :=
  real_he_projected_moments
example :
    ∀ (Z N : ℕ), 1 ≤ Z →
      -(11449 / 10000 : ℝ) * (Z : ℝ) ^ 2 * (min N (2 * Z) : ℝ) ^ ((1 : ℝ) / 3) ≤
      E Z N :=
  real_atomic_stability_Z73
example :
    ∀ (Z N : ℕ), 1 ≤ Z → 1 ≤ N → HasEigenLeThreshold Z N →
      ∃ F : fermionGraph N,
        ‖fermionGraphValue N F‖ ^ 2 = 1 ∧
        formKinetic (graphFormVector F) = -E Z N ∧
        formKinetic (graphFormVector F) ≤
          (11449 / 10000 : ℝ) * (Z : ℝ) ^ 2 * (min N (2 * Z) : ℝ) ^ ((1 : ℝ) / 3) :=
  real_ground_kinetic_Z73
example :
    ∀ (Z N : ℕ), 1 ≤ Z → HasEigenLeThreshold Z N →
      (N : ℝ) < (200000 : ℝ) / 189667 * Z + (6285333 : ℝ) / 1000000 * (Z : ℝ) ^ ((1 : ℝ) / 3) :=
  real_fermion_ionization_s445_v2
example :
    ∀ (Z N : ℕ), 1 ≤ Z →
      (200000 : ℝ) / 189667 * Z + (6285333 : ℝ) / 1000000 * (Z : ℝ) ^ ((1 : ℝ) / 3) ≤ N →
      E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N :=
  real_ionization_s445_nonbinding_v2
example :
    ∀ (Z N : ℕ), 1 ≤ Z → HasEigenLeThreshold Z N →
      (N : ℝ) < (200000 : ℝ) / 189667 * Z + (1084899 : ℝ) / 200000 * (Z : ℝ) ^ ((1 : ℝ) / 3) :=
  real_fermion_ionization_s445_virial
example :
    ∀ (useBall : Bool) (Z N : ℕ), 1 ≤ Z → Z ≤ 118 → HPS7Witness.excluded useBall Z ≤ N →
      E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N :=
  real_ionization_bound_finite_table
example :
    ∀ N : ℕ, 98 ≤ N → E 73 N = E 73 (N - 1) ∧ ¬ HasEigenLeThreshold 73 N :=
  real_ionization_bound_Z73_le_97
example :
    ∀ N : ℕ, 149 ≤ N → E 118 N = E 118 (N - 1) ∧ ¬ HasEigenLeThreshold 118 N :=
  real_ionization_bound_Z118_le_148
example :
    ∀ Φ : fermionGraph 2, ‖fermionGraphValue 2 Φ‖ ^ 2 = 1 →
      WeakEigen 2 (E 2 2) Φ → HeComplementFloor Φ (-(35 / 16 : ℝ)) :=
  real_he_excited_lower
example :
    ∀ φ : HeSpatial.Wave, IsHeGroundSpatialSinglet φ →
      HeSpatial.Gap φ (-(35 / 16 : ℝ) - E 2 2) ∧ (5 / 7 : ℝ) ≤ -(35 / 16 : ℝ) - E 2 2 :=
  real_he_spatial_gap
example :
    ∀ N : ℕ, 3 ≤ N → E 2 N = E 2 (N - 1) ∧ ¬ HasEigenLeThreshold 2 N :=
  real_he_ionization_bound_le_two
example :
    E 2 2 < E 2 1 ∧ ∀ N : ℕ, 3 ≤ N → E 2 N = E 2 (N - 1) ∧ ¬ HasEigenLeThreshold 2 N :=
  real_he_exact_Nc_eq_two
example :
    -(14991 / 2000 : ℝ) ≤ E 3 3 :=
  real_li_three_lower
example :
    E 3 4 < E 3 3 ∧ ∀ N : ℕ, 5 ≤ N → E 3 N = E 3 (N - 1) ∧ ¬ HasEigenLeThreshold 3 N :=
  real_li_exact_Nc_eq_four
example :
    ∀ (Z N : ℕ), 1 ≤ Z → (Z : ℝ) + 180 * (Z : ℝ) ^ ((8 : ℝ) / 9) < N →
      E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N :=
  real_asymptotic_neutrality_sublinear
end W4Ionization.Unconditional

set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut ids : Std.HashMap Name Nat := {}
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Conjectures.UniversalIonization.Stage7.lean.W4Ionization).isPrefixOf mod do continue
    IO.println s!"MODULE {mod} {data.constants.size}"
    for decl in data.constants do
      let n := decl.name
      let deps ← collectAxioms n
      unless deps.all (fun a => #[`propext, `Classical.choice, `Quot.sound].contains a) do
        throwError "unexpected dependencies of {n}: {deps}"
      let pub := (decl matches .thmInfo ..) && !n.isInternalOrNum && !isPrivateName n
      let key := ids.getD n ids.size
      ids := ids.insert n key
      IO.println s!"DECL {mod} {key} {pub} {n}"
"""


def checked(cwd, command):
    result = subprocess.run(command, cwd=cwd, env=ENV, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    output = result.stdout.replace(str(ROOT), "<repo>").replace(str(cwd), "<workspace>")
    for home in (Path.home(), Path.home().resolve()):
        output = output.replace(str(home), "<home>")
    # Also cover paths under a mounted home reached through a symlink.
    output = re.sub(r"/(?:home|Users|mnt(?:/[^/\s]+)?)/[^/\s]+", "<home>", output)
    if result.returncode:
        raise SystemExit(output)
    return output


def collect(cwd, modules):
    names = {f"W4Ionization.{module.split('.')[0]}.{name}": MODULE_ROOT + "W4Ionization." + module
             for module, names in HEADLINES.items() for name in names}
    with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        probe = Path(tmp) / "Audit.lean"
        probe.write_text("".join(f"import {MODULE_ROOT}{m}\n" for m in sorted(modules)) + PROBE +
                         "".join(f"#print axioms {name}\n" for name in names))
        output = checked(cwd, ["lake", "env", "lean", "-j4", "-DwarningAsError=true", probe])
    origins = {}
    sizes = {}
    rows = defaultdict(list)
    labels = {}
    for line in output.splitlines():
        if not line.startswith(("MODULE ", "DECL ")):
            print(line)
        elif line.startswith("MODULE "):
            _, mod, size = line.split()
            sizes[mod.removeprefix(MODULE_ROOT)] = int(size)
        elif line.startswith("DECL "):
            _, mod, key, pub, name = line.split(" ", 4)
            if name in names and pub == "true":
                origins[name] = mod
            rows[mod.removeprefix(MODULE_ROOT)].append((key, pub == "true"))
            labels[key] = name
    if origins != names:
        raise SystemExit(f"Missing or misplaced headline theorems: {names.items() - origins.items()}")
    if sizes.keys() != modules.keys() or any(len(rows[m]) != size for m, size in sizes.items()):
        raise SystemExit("Incomplete Lean module or declaration output")
    print("collectAxioms: allowed=[propext, Classical.choice, Quot.sound] nonstandard=0")
    print("Public theorem = thmInfo excluding isInternalOrNum and isPrivateName")
    print("track modules declarations unique_declarations public_theorems unique_public_theorems")
    tracks = sorted({m.split(".")[1] for m in modules})
    if set(tracks) != {m.split(".")[0] for m in HEADLINES}:
        raise SystemExit("Headline coverage differs from library tracks")
    for track in [*tracks, "GLOBAL"]:
        group = [m for m in modules if track == "GLOBAL" or m.split(".")[1] == track]
        entries = [entry for m in group for entry in rows[m]]
        public = [k for k, pub in entries if pub]
        print(track, len(group), len(entries), len({k for k, _ in entries}), len(public), len(set(public)))
    origins = defaultdict(list)
    for mod in sorted(rows):
        for key, pub in rows[mod]:
            origins[key].append((mod, pub))
    print("repeated_names=", sum(len(items) > 1 for items in origins.values()),
          "extra_occurrences=", sum(len(items) - 1 for items in origins.values()))
    for key in sorted(origins, key=labels.get):
        if len(origins[key]) > 1:
            print("duplicate", labels[key], "public_occurrences=", sum(p for _, p in origins[key]),
                  "modules=", ", ".join(m for m, _ in origins[key]), flush=True)


def main():
    modules = inventory()
    collect(workspace(), modules)
    if inventory() != modules:
        raise SystemExit("Build outputs changed during audit")
    examples = PROBE.count("\nexample :")
    print(f"PASS: {len(modules)} modules, {sum(map(len, HEADLINES.values()))} headline theorems, "
          f"{examples} explicit example assertions")


if __name__ == "__main__":
    main()
