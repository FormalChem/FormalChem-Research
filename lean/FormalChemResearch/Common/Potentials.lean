module

public import FormalChemResearch.Common.PairPotential
public import FormalChemResearch.Common.IntervalExp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace FormalChemResearch.Common

noncomputable section

def well (u : ℝ) := (u - 1)^2 - 1

/-- The factor c encodes length units. c = 1 puts the minimum at unit distance. -/
def lj (c : ℝ) : PairSpec where
  energy s := well (c * s⁻¹ ^ 3)
  smooth := by
    intro s hs
    have h : s ≠ 0 := ne_of_gt hs
    apply ContDiffAt.contDiffWithinAt
    unfold well
    fun_prop (disch := assumption)

/-- Unit zero-crossing distance. -/
def lj12_6 := lj 2

/-- LJ2D and LJ8/LJ9 convention, unit equilibrium distance. -/
def ljPaper := lj 1

def morse (ρ : ℝ) : PairSpec where
  energy s := well (Real.exp (ρ * (1 - Real.sqrt s)))
  smooth := by
    intro s hs
    have h : s ≠ 0 := ne_of_gt hs
    apply ContDiffAt.contDiffWithinAt
    unfold well
    fun_prop (disch := assumption)

theorem lj12_6_energy (s : ℝ) :
    lj12_6.energy s = 4 * (s⁻¹ ^ 6 - s⁻¹ ^ 3) := by
  unfold lj12_6 lj well
  ring

theorem ljPaper_energy (s : ℝ) :
    ljPaper.energy s = s⁻¹ ^ 6 - 2 * s⁻¹ ^ 3 := by
  unfold ljPaper lj well
  ring

theorem lj_rescale {t : ℝ} (ht : t ^ 3 = 2) (s : ℝ) :
    lj12_6.energy (t * s) = ljPaper.energy s := by
  change well (2 * (t * s)⁻¹ ^ 3) = well (1 * s⁻¹ ^ 3)
  rw [inv_pow, mul_pow, ht, mul_inv, inv_pow]
  ring_nf

theorem well_min (u : ℝ) : -1 ≤ well u := by unfold well; linarith [sq_nonneg (u-1)]

theorem lj_min (c s : ℝ) : -1 ≤ (lj c).energy s := well_min _

theorem lj_attains {s c : ℝ} (hc : 0 < c) (hs : s ^ 3 = c) : (lj c).energy s = -1 := by
  change well (c * s⁻¹ ^ 3) = _
  rw [inv_pow, hs, mul_inv_cancel₀ hc.ne']
  norm_num [well]

theorem lj12_6_minimum : ∃ t : ℝ, 0 < t ∧ t ^ 3 = 2 ∧ lj12_6.energy t = -1 := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (f := fun x : ℝ => x ^ 3)
    (show (1 : ℝ) ≤ 2 by norm_num) (by fun_prop) (show (2 : ℝ) ∈ Set.Icc (1^3) (2^3) by
      norm_num [Set.mem_Icc])
  exact ⟨t, lt_of_lt_of_le zero_lt_one ht.1, he, lj_attains (by norm_num) he⟩

theorem ljPaper_minimum : ljPaper.energy 1 = -1 := lj_attains zero_lt_one (one_pow _)

theorem morse_min (ρ s : ℝ) : -1 ≤ (morse ρ).energy s := well_min _

theorem morse_minimum (ρ : ℝ) : (morse ρ).energy 1 = -1 := by
  simp [morse, well]

theorem well_left {u v : ℝ} (h : v < u) (hv : 1 ≤ v) : well v < well u := by
  unfold well
  nlinarith

theorem well_right {u v : ℝ} (h : v < u) (hu : u ≤ 1) : well u < well v := by
  unfold well
  nlinarith

variable {s t c ρ : ℝ}

theorem lj_decreasing (hs : 0 < s) (hst : s < t) (ht : t ^ 3 ≤ c) :
    (lj c).energy t < (lj c).energy s := by
  have hp := hs.trans hst
  have hc : 0 < c := (pow_pos hp 3).trans_le ht
  apply well_left
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (inv_strictAnti₀ hs hst)
      (by positivity) (by decide)) hc
  · rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact ht

theorem lj_increasing (hc : 0 < c) (hs : 0 < s) (hst : s < t) (h : c ≤ s ^ 3) :
    (lj c).energy s < (lj c).energy t := by
  have hp := hs.trans hst
  apply well_right
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (inv_strictAnti₀ hs hst)
      (by positivity) (by decide)) hc
  · rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h

theorem morse_decreasing (hρ : 0 < ρ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    (morse ρ).energy t < (morse ρ).energy s := by
  apply well_left
  · exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
      (sub_lt_sub_left (Real.sqrt_lt_sqrt hs hst) _) hρ)
  · exact Real.one_le_exp (mul_nonneg hρ.le (sub_nonneg.mpr
      ((Real.sqrt_le_sqrt ht).trans_eq Real.sqrt_one)))

theorem morse_increasing (hρ : 0 < ρ) (hs : 1 ≤ s) (hst : s < t) :
    (morse ρ).energy s < (morse ρ).energy t := by
  apply well_right
  · exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
      (sub_lt_sub_left (Real.sqrt_lt_sqrt (zero_le_one.trans hs) hst) _) hρ)
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hρ.le
      (sub_nonpos.mpr (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hs))))

/-- A pair energy cap on the repulsive branch excludes shorter distances. -/
theorem lj_separation (hs : 0 < s) (ht : t ^ 3 ≤ c)
    (h : (lj c).energy s ≤ (lj c).energy t) : t ≤ s :=
  le_of_not_gt fun hst => (lj_decreasing hs hst ht).not_ge h

theorem morse_separation (hρ : 0 < ρ) (hs : 0 ≤ s) (ht : t ≤ 1)
    (h : (morse ρ).energy s ≤ (morse ρ).energy t) : t ≤ s :=
  le_of_not_gt fun hst => (morse_decreasing hρ hs hst ht).not_ge h

end

namespace QInterval

def sqrtPoint (q : ℚ) : ℕ → QInterval
  | 0 => ⟨0, max 1 q, zero_le_one.trans (le_max_left ..)⟩
  | n + 1 =>
    let J := sqrtPoint q n
    if J.midpoint ^ 2 ≤ q then ⟨J.midpoint, J.hi, J.midpoint_bounds.2⟩
    else ⟨J.lo, J.midpoint, J.midpoint_bounds.1⟩

theorem mem_sqrtPoint (q : ℚ) (n : ℕ) : mem (Real.sqrt q) (sqrtPoint q n) := by
  induction n with
  | zero =>
    simp only [sqrtPoint, mem, Rat.cast_zero, Rat.cast_max, Rat.cast_one]
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ?_⟩
    have h : (1 : ℝ) ≤ max 1 (q : ℝ) := le_max_left ..
    exact ⟨zero_le_one.trans h, (le_max_right ..).trans (by nlinarith)⟩
  | succ n ih =>
    rw [sqrtPoint]
    split
    next h => exact ⟨Real.le_sqrt_of_sq_le (by exact_mod_cast h), ih.2⟩
    next h =>
      have hn : 0 ≤ (sqrtPoint q n).lo := by
        clear h ih
        induction n with
        | zero => exact le_rfl
        | succ m hm =>
          rw [sqrtPoint]
          split
          · exact hm.trans (midpoint_bounds _).1
          · exact hm
      have hm := hn.trans (midpoint_bounds _).1
      exact ⟨ih.1, Real.sqrt_le_iff.mpr
        ⟨by exact_mod_cast hm, by exact_mod_cast (le_of_not_ge h)⟩⟩

def sqrt (I : QInterval) (n : ℕ) := hull (sqrtPoint I.lo n) (sqrtPoint I.hi n)

variable {I R : QInterval} {s ρ : ℝ}

theorem mem_sqrt (hs : mem s I) (n : ℕ) : mem (Real.sqrt s) (I.sqrt n) :=
  mem_between (mem_hull_left (mem_sqrtPoint _ _) _) (mem_hull_right _ (mem_sqrtPoint _ _))
    (Real.sqrt_le_sqrt hs.1) (Real.sqrt_le_sqrt hs.2)

def evalWell (I : QInterval) := ((I.sub (point 1)).pow 2).sub (point 1)

theorem mem_evalWell (hs : mem s I) : mem (well s) I.evalWell := by
  have h : mem 1 (point 1) := by simpa using mem_point 1
  exact mem_sub (mem_pow (mem_sub hs h) 2) h

def evalLJ (c : ℚ) (I : QInterval) (h : 0 < I.lo) :=
  evalWell (scaleQ c ((I.inv (.inl h)).pow 3))

theorem mem_evalLJ (c : ℚ) (hs : mem s I) (h : 0 < I.lo) :
    mem ((lj c).energy s) (evalLJ c I h) :=
  mem_evalWell (mem_scaleQ c (mem_pow (mem_inv_pos hs h) 3))

theorem mem_lj12_6 (hs : mem s I) (h : 0 < I.lo) :
    mem (lj12_6.energy s) (evalLJ 2 I h) := by
  simpa only [Rat.cast_ofNat, lj12_6] using mem_evalLJ 2 hs h

theorem mem_ljPaper (hs : mem s I) (h : 0 < I.lo) :
    mem (ljPaper.energy s) (evalLJ 1 I h) := by
  simpa only [Rat.cast_one, ljPaper] using mem_evalLJ 1 hs h

def evalMorse (R I : QInterval) (bits order : ℕ) :=
  evalWell ((R.mul ((point 1).sub (I.sqrt bits))).exp order)

theorem mem_morse (hρ : mem ρ R) (hs : mem s I) (bits order : ℕ) :
    mem ((morse ρ).energy s) (evalMorse R I bits order) := by
  have h : mem 1 (point 1) := by simpa using mem_point 1
  exact mem_evalWell (mem_exp (mem_mul hρ (mem_sub h (mem_sqrt hs bits))) order)

end QInterval
end FormalChemResearch.Common
