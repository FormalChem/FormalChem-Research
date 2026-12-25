module

public import FormalChemResearch.LJ8GlobalMin.Model
public import FormalChemResearch.LJ8GlobalMin.PairBounds
public import FormalChemResearch.LJ8GlobalMin.Forces
public import FormalChemResearch.LJ8GlobalMin.Cuts
public import FormalChemResearch.LJ8GlobalMin.Lift
public import FormalChemResearch.LJ8GlobalMin.Scalar
public import FormalChemResearch.LJ8GlobalMin.Graph
public import FormalChemResearch.LJ8GlobalMin.Witness
public import FormalChemResearch.LJ8GlobalMin.Sublevel
public import FormalChemResearch.LJ8GlobalMin.Checker
public import FormalChemResearch.LJ8GlobalMin.Rigidity
public import FormalChemResearch.LJ8GlobalMin.Assembly
public import FormalChemResearch.LJ8GlobalMin.LJ9

/-!
# `lj8-global-optimality` — v4 clean-slate monograph formal layer

This package is the v4 rewrite of the 3D Lennard–Jones LJ8/LJ9 monograph on
`chemlib@v0.28.0` + `FormalChem@v0.6.2` + `FormalChemResearch.Common`.

## Part I — LJ8 (kernel-verified spine)

* `Model`, `PairBounds`, `Forces`: exact `ljPaper` energy (`Config 3 N`,
  `pairSum`), pair inequalities, virial and axial force balance, dilation.
* `Cuts`: LP dual / Farkas soundness, traceless-tensor and centred-Gram PSD
  cuts, rank-three distance moment inequality, weak-edge counting and
  vertex-deletion lower bounds.
* `Lift`, `Scalar`: squared-distance lift `zOf`, quadratic rows, box lower
  bounds, Bernstein scalar certificates and cut-point splitting.
* `Graph`: weak masks, the `153240326` candidate and the archived 1,055
  non-candidate mask inventory, mirror involution.
* `Witness`, `Sublevel`: exact rational witnesses, energy-only separation and
  diameter bounds, reflection symmetry.
* `Checker`: pure-Lean dual / Farkas / order tree replay checker and
  `checkLeaf_sound`, `tree_excludes`.
* `Rigidity`: Fréchet stationarity, rigid-motion slice and the gluing engine.
* `Assembly`: the LJ8 assembly theorem, exact energy interval of width
  `2 · 10⁻⁴⁸`, and the `L8 ≥ -19821489193/10⁹` floor.

## Part II — LJ9 (conditional soundness assembly)

* `LJ9`: the `Replay` interface, the conditional theorem
  `lj9_global_optimality_and_uniqueness`, the `C_{2v}` witness, and the
  deletion filter with the `L8` floor discharged from Part I.
-/

@[expose] public section

namespace FormalChemResearch.LJ8GlobalMin

open FormalChemResearch.Common

/-- Summary record of the Part I headline statements. -/
structure LJ8Summary : Prop where
  energyWidth : exactEnergyUpper - exactEnergyLower = 2 / 10 ^ 48 ∧ exactEnergyUpper < U8
  witnessUpper : CollisionFree csConfig ∧ energy 8 csConfig < U8
  reflection : permute csConfig csReflect = rigid csConfig QRefl 0
  diameter :
    (∀ Y : Config 3 6, CollisionFree Y → -(3267 : ℝ) / 257 ≤ energy 6 Y) →
      ∀ (X : Config 3 8), CollisionFree X → energy 8 X ≤ U8 →
        ∀ i j : Fin 8, sqDist X i j < (24827 / 10000 : ℝ) ^ 2
  separation :
    (∀ Y : Config 3 7, CollisionFree Y → -(165053841681 : ℝ) / 10000000000 ≤ energy 7 Y) →
      ∀ (X : Config 3 8), CollisionFree X → energy 8 X ≤ U8 →
        ∀ i j : Fin 8, i ≠ j → (83647 / 100000 : ℝ) ^ 2 < sqDist X i j
  axialBalance : ∀ (X : Config 3 8), CollisionFree X → Stationary 8 X →
    vir (sqDist X 0 1) +
        (∑ k : Fin 6, force (sqDist X 0 1) (sqDist X 0 (otherSix k))
          (sqDist X 1 (otherSix k))) = 0

/-- Summary record of the Part I replay checker soundness statements. -/
structure LJ8CheckerSummary : Prop where
  scalarSound : ∀ (s : Scalar) (a b : ℤ) (q : ℝ), s.good a b → 0 < q → Inside a b q →
    0 ≤ s.val q
  dualSound : ∀ (B : Box 28) (ord : List (Fin 28 × Fin 28)) (X : Config 3 8),
    CollisionFree X → Stationary 8 X → energy 8 X ≤ U8 →
      (∀ e, (B e).mem (qOf X e)) →
      (∀ (i j : Fin 28), (i, j) ∈ ord → qOf X j ≤ qOf X i) →
      (∀ e, qOf X e ≤ 9) → ∀ d : DualCert, checkDual ord B d = true → False
  leafSound : LeafSound (checkLeaf (ord := [])) (LeafPred [])

end FormalChemResearch.LJ8GlobalMin

namespace FormalChemResearch.LJ9GlobalMin

open FormalChemResearch.Common
open FormalChemResearch.LJ8GlobalMin

/-- Summary record of the Part II headline statements. -/
structure LJ9Summary : Prop where
  witness : CollisionFree c2vConfig ∧ energy 9 c2vConfig < U9
  conditional : ∀ {Y : Config 3 9} {R : ℝ} {K : ℕ} {basis : Fin 21 → Config 3 9},
    Replay Y R K basis →
      GlobalMinimizer 9 Y ∧ ∀ X : Config 3 9, GlobalMinimizer 9 X ↔ congruent X Y
  deletion : ∀ {X : Config 3 9}, CollisionFree X → energy 9 X ≤ U9 →
    ∀ (S : Finset (Fin 9)), S.card = 1 ∨ S.card = 2 ∨ S.card = 3 →
      (∀ Z : Config 3 (9 - S.card), CollisionFree Z →
        deletionFloor S.card ≤ energy (9 - S.card) Z) →
      ((incidentPairs Sᶜ).filter fun p => -(1 / 8 : ℝ) ≤ ljPair (sqDist X p.1 p.2)).card ≤
        if S.card = 1 then 4 else if S.card = 2 then 8 else 10

end FormalChemResearch.LJ9GlobalMin
