module

public import FormalChemResearch.LJ2DCrystallization.Potential
public import FormalChemResearch.Common.Main

@[expose] public section

noncomputable section

open FormalChemResearch.Common

namespace FormalChemResearch.LJ2DCrystallization.Shared

/-!
# Shared interval and replay stack

Native consumption of `Common.QInterval`, `Common.Certificate`, and
`Common.Replay` on the shared `ljPaper` potential.
-/

/-- The rational unit interval `[1, 2]`. -/
def unitInterval : QInterval := ⟨1, 2, by norm_num⟩

theorem unitInterval_lo_pos : 0 < unitInterval.lo := by norm_num [unitInterval]

/-- Soundness of interval evaluation for the shared potential. -/
theorem ljPaper_interval_sound (I : QInterval) (h : 0 < I.lo) {x : ℝ}
    (hx : QInterval.mem x I) :
    QInterval.mem (ljPaper.energy x) (QInterval.evalLJ 1 I h) :=
  QInterval.mem_ljPaper hx h

/-- The same interval evaluation is sound for the Part I squared-distance
potential. -/
theorem ljPair_interval_sound (I : QInterval) (h : 0 < I.lo) {x : ℝ}
    (hx : QInterval.mem x I) :
    QInterval.mem (LJ2DSeparationAndWitness.ljPair x) (QInterval.evalLJ 1 I h) := by
  rw [← ljPaper_energy_eq_ljPair]
  exact QInterval.mem_ljPaper hx h

/-- The interval evaluation certifies nonpositivity on `[1, 2]`. -/
theorem ljPaper_nonpos_on_Icc_one_two {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    ljPaper.energy x ≤ 0 := by
  have hmem : QInterval.mem x unitInterval := by
    constructor
    · simpa [unitInterval] using hx.1
    · simpa [unitInterval] using hx.2
  have h := QInterval.mem_ljPaper hmem unitInterval_lo_pos
  have hhi : (QInterval.evalLJ 1 unitInterval (by norm_num [unitInterval] : 0 < unitInterval.lo)).hi ≤ 0 := by
    decide +kernel
  have hhi' : (QInterval.evalLJ 1 unitInterval unitInterval_lo_pos).hi ≤ 0 := hhi
  exact h.2.trans (by exact_mod_cast hhi')

/-- A one-dimensional leaf check certifying `ljPaper.energy (x 0) ≤ 0` from
the rational interval evaluation. -/
def energyLeafCheck (B : Box 1) (kind : LeafKind) (_data : ℚ) : Bool :=
  match kind with
  | .interval =>
      if h : 0 < (B 0).lo then
        decide ((QInterval.evalLJ 1 (B 0) h).hi ≤ 0)
      else false
  | _ => false

theorem energyLeafCheck_sound {B : Box 1} {kind : LeafKind} {data : ℚ}
    (hcheck : energyLeafCheck B kind data = true)
    (x : Fin 1 → ℝ) (hx : Box.mem x B) :
    ljPaper.energy (x 0) ≤ 0 := by
  cases kind with
  | interval =>
      by_cases hlo : 0 < (B 0).lo
      · have hcheck' : decide ((QInterval.evalLJ 1 (B 0) hlo).hi ≤ 0) = true := by
          simpa [energyLeafCheck, hlo] using hcheck
        have hle : (QInterval.evalLJ 1 (B 0) hlo).hi ≤ 0 := of_decide_eq_true hcheck'
        have hmem := QInterval.mem_ljPaper (hx 0) hlo
        exact hmem.2.trans (by exact_mod_cast hle)
      · simp [energyLeafCheck, hlo] at hcheck
  | dual => simp [energyLeafCheck] at hcheck
  | farkas => simp [energyLeafCheck] at hcheck
  | order => simp [energyLeafCheck] at hcheck
  | quadratic => simp [energyLeafCheck] at hcheck

/-- A split of the unit interval at `3/2`. -/
def unitSplit : Split (fun _ : Fin 1 => unitInterval) where
  axis := 0
  cut := 3 / 2
  lower := by norm_num [unitInterval]
  upper := by norm_num [unitInterval]

/-- A two-leaf replay tree covering the unit interval. -/
def unitTree : Tree ℚ (fun _ : Fin 1 => unitInterval) :=
  .branch unitSplit (.leaf .interval 0) (.leaf .interval 0)

theorem unitTree_check : checkTree energyLeafCheck unitTree = true := by
  decide +kernel

/-- Replay soundness gives nonpositivity of `ljPaper.energy` on the unit
interval. -/
theorem ljPaper_nonpos_via_replay {x : Fin 1 → ℝ}
    (hx : Box.mem x (fun _ : Fin 1 => unitInterval)) :
    ljPaper.energy (x 0) ≤ 0 := by
  have hP := checkTree_sound (check := energyLeafCheck)
    (P := fun y : Fin 1 → ℝ => ljPaper.energy (y 0) ≤ 0)
    (fun B k b hb y hy => energyLeafCheck_sound hb y hy) unitTree_check x hx
  exact hP

end FormalChemResearch.LJ2DCrystallization.Shared
