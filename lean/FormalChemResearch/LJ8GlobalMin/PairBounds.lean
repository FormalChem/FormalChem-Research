module

public import FormalChemResearch.LJ8GlobalMin.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pair-potential bounds for the 3D Lennard–Jones potential

All statements concern the unit-equilibrium convention `ljPair q = q⁻¹^6 - 2 q⁻¹^3`
viewed as a function of the squared distance `q > 0`.  These are the elementary
potential inequalities consumed by the separation, diameter, census and replay layers.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-- The pair potential as a function of the squared distance. -/
abbrev ljPair (q : ℝ) : ℝ := ljPaper.energy q

theorem ljPair_eq (q : ℝ) : ljPair q = q⁻¹ ^ 6 - 2 * q⁻¹ ^ 3 := ljPaper_energy q

/-- Weak-edge threshold: a pair is weak when its energy is at least `-1/4`. -/
def WeakPair (q : ℝ) : Prop := -(1 / 4 : ℝ) ≤ ljPair q

theorem ljPair_eq_square (q : ℝ) : ljPair q = (q⁻¹ ^ 3 - 1) ^ 2 - 1 := by
  rw [ljPair_eq]; ring

theorem ljPair_ge_neg_one (q : ℝ) : -1 ≤ ljPair q := by
  rw [ljPair_eq_square]
  linarith [sq_nonneg (q⁻¹ ^ 3 - 1)]

theorem ljPair_eq_neg_one_iff {q : ℝ} (hq : 0 < q) : ljPair q = -1 ↔ q = 1 := by
  rw [ljPair_eq_square]
  constructor
  · intro h
    have h' : (q⁻¹ ^ 3 - 1) ^ 2 = 0 := by linarith
    have hc : q⁻¹ ^ 3 = 1 := by
      have := (pow_eq_zero_iff (n := 2) (by norm_num : (2 : ℕ) ≠ 0)).mp h'
      linarith
    have hq3 : q ^ 3 = 1 := by
      have := congrArg (fun x : ℝ => x⁻¹) hc
      simpa [inv_pow] using this
    have hpos : 0 < q ^ 2 + q + 1 := by positivity
    have hfac : (q - 1) * (q ^ 2 + q + 1) = 0 := by nlinarith [hq3]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  · intro h
    subst h
    simp

/-! ### The weak-edge threshold via cubic roots -/

theorem ljPair_ge_neg_quarter_iff (q : ℝ) (hq : 0 < q) :
    ljPair q ≥ -(1 / 4 : ℝ) ↔ (q ^ 3 - 4) ^ 2 ≥ 12 := by
  have hpoly : (ljPair q + 1 / 4) * (4 * q ^ 6) = (q ^ 3 - 4) ^ 2 - 12 := by
    rw [ljPair_eq]
    field_simp [hq.ne']
    ring
  calc
    ljPair q ≥ -(1 / 4 : ℝ) ↔ 0 ≤ ljPair q + 1 / 4 := by
      constructor <;> intro h <;> linarith only [h]
    _ ↔ 0 ≤ (ljPair q + 1 / 4) * (4 * q ^ 6) :=
      (mul_nonneg_iff_of_pos_right (by positivity)).symm
    _ ↔ _ := by rw [hpoly, sub_nonneg]

theorem ljPair_ge_neg_quarter_iff_branches (q : ℝ) (hq : 0 < q) :
    ljPair q ≥ -(1 / 4 : ℝ) ↔ q ^ 3 ≤ 4 - 2 * Real.sqrt 3 ∨ 4 + 2 * Real.sqrt 3 ≤ q ^ 3 := by
  have hroot : (2 * Real.sqrt 3) ^ 2 = 12 := by
    nlinarith only [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)]
  rw [ljPair_ge_neg_quarter_iff q hq, ← hroot, ge_iff_le, sq_le_sq,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 3)]
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith only [h'.1], by linarith only [h'.2]⟩)
  · rintro (h | h)
    · exact (show 2 * Real.sqrt 3 ≤ -(q ^ 3 - 4) by linarith only [h]).trans (neg_le_abs _)
    · exact (show 2 * Real.sqrt 3 ≤ q ^ 3 - 4 by linarith only [h]).trans (le_abs_self _)

/-- A weak pair at squared distance `q ≥ (9013/10000)²` lies above the upper cubic root. -/
theorem ljPair_ge_neg_quarter (q : ℝ) (hq : 0 < q)
    (hweak : 4 + 2 * Real.sqrt 3 ≤ q ^ 3) : -(1 / 4 : ℝ) ≤ ljPair q :=
  (ljPair_ge_neg_quarter_iff_branches q hq).mpr (Or.inr hweak)

private theorem shortRoot_lt_rmin_cube :
    4 - 2 * Real.sqrt 3 < ((9013 / 10000 : ℝ) ^ 2) ^ 3 := by
  by_contra! h
  have hdiff : 2 * Real.sqrt 3 ≤ 4 - ((9013 / 10000 : ℝ) ^ 2) ^ 3 := by
    linarith only [h]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt 3) hdiff 2
  have hroot := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  nlinarith only [hsq, hroot]

theorem rmin_9013_eliminates_short_weak (q : ℝ) (hq : (9013 / 10000 : ℝ) ^ 2 ≤ q)
    (hweak : ljPair q ≥ -(1 / 4 : ℝ)) : 4 + 2 * Real.sqrt 3 ≤ q ^ 3 := by
  have hpos : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hcube := pow_le_pow_left₀ (by positivity) hq 3
  have hlo : 4 - 2 * Real.sqrt 3 < q ^ 3 := shortRoot_lt_rmin_cube.trans_le hcube
  exact ((ljPair_ge_neg_quarter_iff_branches q hpos).mp hweak).resolve_left (not_le_of_gt hlo)

private theorem cube_lt_weakRoot {q : ℝ} (hsq : (q ^ 3 - 4) ^ 2 < 12) :
    q ^ 3 < 4 + 2 * Real.sqrt 3 := by
  by_contra! h
  have hdiff : 2 * Real.sqrt 3 ≤ q ^ 3 - 4 := by linarith only [h]
  have hge := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt 3) hdiff 2
  have hroot := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  nlinarith only [hsq, hge, hroot]

/-- The squared-distance lower endpoint for weak edges at the stationary separation. -/
theorem rmin_9013_weak_sqDist_gt (q : ℝ) (hq : (9013 / 10000 : ℝ) ^ 2 ≤ q)
    (hweak : ljPair q ≥ -(1 / 4 : ℝ)) : (1954305 / 1000000 : ℝ) < q := by
  have hlo := cube_lt_weakRoot (q := 1954305 / 1000000) (by norm_num)
  have hroot := rmin_9013_eliminates_short_weak q hq hweak
  by_contra! h
  exact (not_lt_of_ge (hroot.trans (pow_le_pow_left₀ (by positivity) h 3))) hlo

theorem ljPair_lt_neg_quarter_of_lt_weak_root (q : ℝ)
    (hq : (9013 / 10000 : ℝ) ^ 2 ≤ q) (hupper : q ^ 3 < 4 + 2 * Real.sqrt 3) :
    ljPair q < -(1 / 4 : ℝ) :=
  lt_of_not_ge fun h => (not_le_of_gt hupper) (rmin_9013_eliminates_short_weak q hq h)

/-- The rational upper endpoint of the strong region: `QLOW` from the certified data. -/
def qlow : ℝ := 2200352685077939 / 1125899906842624

theorem ljPair_lt_neg_quarter_of_le_qlow (q : ℝ) (hq : (9013 / 10000 : ℝ) ^ 2 ≤ q)
    (hupper : q ≤ qlow) : ljPair q < -(1 / 4 : ℝ) :=
  ljPair_lt_neg_quarter_of_lt_weak_root q hq
    ((pow_le_pow_left₀ (by positivity : 0 ≤ q) hupper 3).trans_lt
      (cube_lt_weakRoot (by norm_num [qlow])))

/-! ### Monotonicity on the two branches -/

theorem ljPair_strictMonoOn : StrictMonoOn ljPair (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hinv := (inv_lt_inv₀ hb0 ha0).2 hab
  have hcube : b⁻¹ ^ 3 < a⁻¹ ^ 3 :=
    pow_lt_pow_left₀ hinv (inv_nonneg.mpr hb0.le) (by decide : 3 ≠ 0)
  have hone : a⁻¹ ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ (by positivity : 0 ≤ a⁻¹) (inv_le_one_of_one_le₀ ha1) 3
  have hprod : 0 < (a⁻¹ ^ 3 - b⁻¹ ^ 3) * (2 - a⁻¹ ^ 3 - b⁻¹ ^ 3) :=
    mul_pos (sub_pos.mpr hcube) (by linarith only [hcube, hone])
  simp only [ljPair_eq]
  nlinarith only [hprod, (by ring : a⁻¹ ^ 6 = (a⁻¹ ^ 3) ^ 2),
    (by ring : b⁻¹ ^ 6 = (b⁻¹ ^ 3) ^ 2)]

theorem ljPair_strictAntiOn : StrictAntiOn ljPair (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have hinv := (inv_lt_inv₀ hb.1 ha.1).2 hab
  have hcube : b⁻¹ ^ 3 < a⁻¹ ^ 3 :=
    pow_lt_pow_left₀ hinv (inv_nonneg.mpr hb.1.le) (by decide : 3 ≠ 0)
  have hone : 1 ≤ b⁻¹ ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (one_le_inv₀ hb.1 |>.2 hb.2) 3
  have hprod : 0 < (a⁻¹ ^ 3 - b⁻¹ ^ 3) * (a⁻¹ ^ 3 + b⁻¹ ^ 3 - 2) :=
    mul_pos (sub_pos.mpr hcube) (by linarith only [hcube, hone])
  simp only [ljPair_eq]
  nlinarith only [hprod, (by ring : a⁻¹ ^ 6 = (a⁻¹ ^ 3) ^ 2),
    (by ring : b⁻¹ ^ 6 = (b⁻¹ ^ 3) ^ 2)]

/-- The strong-region upper endpoint used by the graph census. -/
def strongHi : ℝ := 4400705370155879 / 2251799813685248

/-- The weak-region lower endpoint used by the graph census. -/
def weakLo : ℝ := 2200352685077939 / 1125899906842624

theorem weakLo_eq_qlow : weakLo = qlow := rfl

/-- The separating-diameter square used throughout: `(24827/10000)²`. -/
def diameterSq : ℚ := (24827 / 10000) ^ 2

/-- The LJ8 energy ceiling `U8 = -396429783843/20000000000 = -1982148919215/10^11`. -/
def U8 : ℝ := -(1982148919215 : ℝ) / 100000000000

theorem U8_eq : U8 = -(396429783843 : ℝ) / 20000000000 := by
  unfold U8; norm_num

theorem U8_pos_form : (0 : ℝ) < -U8 := by
  unfold U8; norm_num

end FormalChemResearch.LJ8GlobalMin
