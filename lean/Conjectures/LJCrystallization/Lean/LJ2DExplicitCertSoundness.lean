import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Conjectures.LJCrystallization.Lean.LJBochnerKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open LJBochnerKernel MeasureTheory Set

noncomputable section
namespace LJ2DExplicitCertSoundness

/-- The normalized power law of order 2p. -/
def hNorm (r σ : ℝ) (p : ℕ) : ℝ := ((1 + (r / σ)^2)^p)⁻¹

/-- Ordinary Laguerre polynomials, in the normalization used by the solver. -/
def laguerrePoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 1 - x
  | n + 2, x => ((2 * (n : ℝ) + 3 - x) * laguerrePoly (n+1) x -
      (n+1 : ℝ) * laguerrePoly n x) / (n+2 : ℝ)

theorem laguerrePoly_zero (n : ℕ) : laguerrePoly n 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [laguerrePoly]
  | more n h₀ h₁ =>
    rw [laguerrePoly, h₀, h₁, div_eq_iff (by positivity)]
    ring

def sigma : Fin 6 → ℚ := ![9/10, 27/20, 9/10, 27/20, 13/20, 39/50]
def order : Fin 6 → ℕ := ![3, 3, 4, 4, 6, 6]

/-- Exact decimals of the n_lag = 40 run, with its first coefficient adjusted
to enforce the order-six identity over the rationals. -/
def powerCoeff : Fin 6 → ℚ :=
  ![733585845565969090528657 / 85030560000000000000000,
    -2719489225480713 / 2500000000000000,
    -974371134601601 / 25000000000000,
    -293142204095231 / 400000000000000,
    1 / 100,
    -1432838228318739 / 10000000000000000]

def lagCoeff : Fin 41 → ℚ :=
  ![6385734595020773 / 200000000000000,
    2600344541587651 / 500000000000000,
    4172928575684527 / 10000000000000000,
    347763044240557 / 400000000000000,
    23954776260796687 / 50000000000000000,
    5016567686133141 / 50000000000000000,
    408569412941699 / 62500000000000000,
    2349325779162041 / 100000000000000000,
    649698638624587 / 31250000000000000,
    6300461943016567 / 500000000000000000,
    75588025100343 / 80000000000000000,
    4358722884974777 / 5000000000000000000,
    7809872547143319 / 2500000000000000000,
    12592543565733579 / 10000000000000000000,
    -3754479172234919 / 10000000000000000000,
    15150739704207969 / 100000000000000000000,
    2773555489851679 / 5000000000000000000,
    17378283825583317 / 100000000000000000000,
    -4001672031061609 / 50000000000000000000,
    3164525109123669 / 100000000000000000000,
    9959716735548463 / 100000000000000000000,
    12945783748569649 / 500000000000000000000,
    -19478752328412647 / 1000000000000000000000,
    302811787135549 / 50000000000000000000,
    23024227503942207 / 1000000000000000000000,
    814402927326113 / 100000000000000000000,
    -538539807667769 / 100000000000000000000,
    -25149503526356563 / 10000000000000000000000,
    1354334896140707 / 400000000000000000000,
    15901741345147091 / 5000000000000000000000,
    13189468107765337 / 50000000000000000000000,
    -1643389121925267 / 2500000000000000000000,
    2695230378523197 / 50000000000000000000000,
    63659415136769 / 125000000000000000000,
    1396938357453753 / 5000000000000000000000,
    -2172482722441069 / 500000000000000000000000,
    -4537646591369633 / 100000000000000000000000,
    27490855114715473 / 1000000000000000000000000,
    5097104899887939 / 100000000000000000000000,
    28829918863884093 / 1000000000000000000000000,
    5993572183892653 / 1000000000000000000000000]

def c40 : Fin 47 → ℚ := Fin.append powerCoeff lagCoeff

def powerPart (r : ℝ) : ℝ := ∑ j, (powerCoeff j : ℝ) * hNorm r (sigma j) (order j)
def lagPart (r : ℝ) : ℝ :=
  ∑ j, (lagCoeff j : ℝ) * (laguerrePoly j (2 * Real.pi * r^2) * Real.exp (-Real.pi * r^2))
def f40Rat (r : ℝ) : ℝ := powerPart r + lagPart r

theorem f40Rat_zero_eq_sum_coeffs : f40Rat 0 = ∑ j : Fin 47, (c40 j : ℝ) := by
  rw [show (∑ j : Fin 47, (c40 j : ℝ)) = _ from Fin.sum_univ_add (a := 6) (b := 41) _]
  simp [f40Rat, powerPart, lagPart, hNorm, laguerrePoly_zero, c40, Fin.append_left,
    Fin.append_right]

theorem leading_tail_exact :
    powerCoeff 0 * sigma 0 ^ 6 + powerCoeff 1 * sigma 1 ^ 6 = -2 := by norm_num [powerCoeff, sigma]

theorem subleading_tail_bound :
    -3 * (powerCoeff 0 * sigma 0 ^ 8 + powerCoeff 1 * sigma 1 ^ 8) +
      powerCoeff 2 * sigma 2 ^ 8 + powerCoeff 3 * sigma 3 ^ 8 < -8/10000 := by norm_num [powerCoeff, sigma]

theorem leading_coefficient_adjustment :
    |powerCoeff 0 - 431365996863933 / 50000000000000| < 1/10^11 := by norm_num [powerCoeff, sigma]

private theorem coefficient_sum :
    (∑ j, powerCoeff j) + (∑ j, lagCoeff j) = 3594799231780301069821318357261 / 531441000000000000000000000000 := by
  norm_num [Fin.sum_univ_succ, powerCoeff, lagCoeff]

private theorem f40_zero_value : f40Rat 0 = 3594799231780301069821318357261 / 531441000000000000000000000000 := by
  rw [f40Rat_zero_eq_sum_coeffs, show (∑ j : Fin 47, (c40 j : ℝ)) = _ from Fin.sum_univ_add (a := 6) (b := 41) _]
  simp only [c40, Fin.append_left, Fin.append_right]
  have h := congrArg (fun q : ℚ => (q : ℝ)) coefficient_sum
  push_cast at h
  exact h

theorem f40Rat_lower_bound_numeric :
    -(1 / 2 : ℝ) * f40Rat 0 > -(33821245 : ℝ) / 10000000 := by
  rw [f40_zero_value]
  norm_num

/-- Gap to the decimal triangular reference recorded by the solver. -/
theorem f40Rat_gap_to_tri_reference :
    0 < (-3.38212347861107 : ℝ) - (-(1/2 : ℝ)*f40Rat 0) ∧
      (-3.38212347861107 : ℝ) - (-(1/2 : ℝ)*f40Rat 0) < 1.02/10^6 := by
  rw [f40_zero_value]
  norm_num

/-- Separation from the six reported energies rounded to six decimal places. -/
theorem lj2d_explicit_bound_rules_out_competitors
    (e : ℝ) (he : e ∈ ({-3.011433, -3.007542, -2.670443, -2.289838,
      -1.816154, -1.034732} : Finset ℝ)) :
    0.37 < e - (-(1 / 2 : ℝ) * f40Rat 0) := by
  rw [f40_zero_value]
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem laguerre_abs (n : ℕ) (x A : ℝ) (hx : 0 ≤ x) (hA : 3 + x ≤ A) :
    |laguerrePoly n x| ≤ A ^ n := by
  have ha : 1 ≤ A := by linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [laguerrePoly]
  | one =>
    simp only [laguerrePoly, pow_one, abs_le]
    constructor <;> linarith
  | more n h₀ h₁ =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have he : |2 * (n : ℝ) + 3 - x| ≤ 2 * n + 3 + x := abs_le.mpr ⟨by linarith, by linarith⟩
    have hp := pow_le_pow_right₀ ha (Nat.le_succ n)
    have hc : 2 * (n : ℝ) + 3 + x + (n+1) ≤ A * (n+2) := by
      nlinarith [mul_nonneg hn hx, mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ (n : ℝ)+2 by positivity)]
    rw [laguerrePoly, abs_div, abs_of_pos (show (0 : ℝ) < n+2 by positivity),
      div_le_iff₀ (by positivity)]
    calc
      _ ≤ _ := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < n+1 by positivity)]
      _ ≤ (2 * (n : ℝ) + 3 + x) * A^(n+1) + (n+1 : ℝ) * A^(n+1) :=
        add_le_add (mul_le_mul he h₁ (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (h₀.trans hp) (by positivity))
      _ ≤ _ := by
        calc
          _ = (2 * (n : ℝ) + 3 + x + (n+1)) * A^(n+1) := by ring
          _ ≤ (A * (n+2 : ℝ)) * A^(n+1) := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by ring

def shortWeight : Fin 47 → ℚ :=
  Fin.append (fun _ : Fin 6 => 1) (fun j : Fin 41 => (7/2 : ℚ)^j.val)

private theorem hNorm_abs_le_one (r σ : ℝ) (p : ℕ) : |hNorm r σ p| ≤ 1 := by
  have h := one_le_pow₀ (show 1 ≤ 1 + (r/σ)^2 by linarith [sq_nonneg (r/σ)]) (n := p)
  rw [hNorm, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ h

theorem f40_short_uniform (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/20) :
    |f40Rat r| ≤ ∑ j : Fin 47, |(c40 j : ℝ)| * (shortWeight j : ℝ) := by
  have hr2 : r^2 ≤ (1/20 : ℝ)^2 := pow_le_pow_left₀ hr hr' 2
  have hx : 3 + 2 * Real.pi * r^2 ≤ 7/2 := by
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg r)]
  have hex : Real.exp (-Real.pi * r^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg r))
  rw [show (∑ j : Fin 47, |(c40 j : ℝ)| * (shortWeight j : ℝ)) = _ from Fin.sum_univ_add (a := 6) (b := 41) _]
  simp only [shortWeight, c40, Fin.append_left, Fin.append_right, Rat.cast_one, Rat.cast_pow,
    Rat.cast_div, Rat.cast_ofNat, mul_one]
  refine (abs_add_le ..).trans (add_le_add ((Finset.abs_sum_le_sum_abs ..).trans ?_)
    ((Finset.abs_sum_le_sum_abs ..).trans ?_))
  · apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hNorm_abs_le_one ..)
  · apply Finset.sum_le_sum
    intro j _
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) hex).trans
      (laguerre_abs _ _ _ (by positivity) hx)) (abs_nonneg _)

private theorem short_weighted_numeric :
    (∑ j : Fin 6, |powerCoeff j|) + (∑ j : Fin 41, |lagCoeff j| * (7/2 : ℚ)^j.val) < 4*10^15 := by
  norm_num [Fin.sum_univ_succ, powerCoeff, lagCoeff, Fin.val_succ]

theorem short_range_lj_dominance (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/20) :
    f40Rat r ≤ ljPotential r ∧ (20:ℝ)^12 - 2*20^6 ≤ ljPotential r ∧
    4*10^15 < (20:ℝ)^12 - 2*20^6 := by
  have hi : 20 ≤ r⁻¹ := (le_inv_comm₀ (by norm_num) hr).mpr (by simpa [one_div] using hr')
  have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) hi 6
  have hv : (20:ℝ)^12 - 2*20^6 ≤ ljPotential r := by
    unfold ljPotential
    nlinarith [mul_nonneg (sub_nonneg.mpr h6) (show 0 ≤ r⁻¹^6 + (20:ℝ)^6 - 2 by linarith [sq_nonneg (r⁻¹ ^ 3)])]
  refine ⟨?_, hv, by norm_num⟩
  apply (le_abs_self _).trans ((f40_short_uniform r hr.le hr').trans ?_)
  refine le_trans ?_ hv
  rw [show (∑ j : Fin 47, |(c40 j : ℝ)| * (shortWeight j : ℝ)) = _ from Fin.sum_univ_add (a := 6) (b := 41) _]
  simp only [shortWeight, c40, Fin.append_left, Fin.append_right, Rat.cast_one, mul_one]
  have h : (∑ j : Fin 6, |(powerCoeff j : ℝ)|) +
      (∑ j : Fin 41, |(lagCoeff j : ℝ)| * ((7/2 : ℚ)^j.val : ℚ)) < (4:ℝ)*10^15 := by
    exact_mod_cast short_weighted_numeric
  exact h.le.trans (by norm_num)


private theorem hNorm_scaled (r σ : ℝ) (hr : 0 < r) (hσ : 0 < σ) (p : ℕ) :
    hNorm r σ p = ((σ * r⁻¹)^2)^p / (1 + (σ * r⁻¹)^2)^p := by
  rw [hNorm, ← inv_pow, ← div_pow]
  congr 1
  field_simp
  ring

private theorem cubic_remainder (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ t^3/(1+t)^3 - (t^3 - 3*t^4) ∧
    t^3/(1+t)^3 - (t^3 - 3*t^4) ≤ 6*t^5 := by
  have hd : 0 < (1+t)^3 := by positivity
  constructor
  · rw [sub_nonneg, le_div_iff₀ hd, ← sub_nonneg]
    ring_nf
    positivity
  · rw [sub_le_iff_le_add, div_le_iff₀ hd, ← sub_nonneg]
    ring_nf
    positivity

theorem hNorm_six_remainder (r σ : ℝ) (hr : 0 < r) (hσ : 0 < σ) :
    0 ≤ hNorm r σ 3 - (σ^6 * r⁻¹^6 - 3*σ^8*r⁻¹^8) ∧
    hNorm r σ 3 - (σ^6 * r⁻¹^6 - 3*σ^8*r⁻¹^8) ≤ 6*σ^10*r⁻¹^10 := by
  rw [hNorm_scaled _ _ hr hσ]
  convert cubic_remainder ((σ*r⁻¹)^2) (sq_nonneg _) using 1 <;> ring_nf

private theorem quartic_bounds (t : ℝ) (ht : 0 ≤ t) :
    t^4 - 4*t^5 ≤ t^4/(1+t)^4 ∧ t^4/(1+t)^4 ≤ t^4 := by
  have hd : 0 < (1+t)^4 := by positivity
  constructor
  · rw [le_div_iff₀ hd, ← sub_nonneg]
    ring_nf
    positivity
  · rw [div_le_iff₀ hd, ← sub_nonneg]
    ring_nf
    positivity

theorem hNorm_eight_bounds (r σ : ℝ) (hr : 0 < r) (hσ : 0 < σ) :
    σ^8*r⁻¹^8 - 4*σ^10*r⁻¹^10 ≤ hNorm r σ 4 ∧ hNorm r σ 4 ≤ σ^8*r⁻¹^8 := by
  rw [hNorm_scaled _ _ hr hσ]
  convert quartic_bounds ((σ*r⁻¹)^2) (sq_nonneg _) using 1 <;> ring_nf

theorem hNorm_twelve_bounds (r σ : ℝ) (hr : 0 < r) (hσ : 0 < σ) :
    0 ≤ hNorm r σ 6 ∧ hNorm r σ 6 ≤ σ^12*r⁻¹^12 := by
  rw [hNorm_scaled _ _ hr hσ]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ((σ*r⁻¹)^2)^6 := div_le_self (by positivity)
      (one_le_pow₀ (by linarith [sq_nonneg (σ*r⁻¹)]))
    _ = _ := by ring

private theorem power_tail (r : ℝ) (hr : 0 < r) :
    powerPart r ≤ -2*r⁻¹^6 - (8/10000)*r⁻¹^8 + 200*r⁻¹^10 + r⁻¹^12 := by
  have h₀ := (hNorm_six_remainder r (9/10) hr (by norm_num)).2
  have h₁ := (hNorm_six_remainder r (27/20) hr (by norm_num)).1
  have h₂ := (hNorm_eight_bounds r (9/10) hr (by norm_num)).1
  have h₃ := (hNorm_eight_bounds r (27/20) hr (by norm_num)).1
  have h₄ := (hNorm_twelve_bounds r (13/20) hr (by norm_num)).2
  have h₅ := (hNorm_twelve_bounds r (39/50) hr (by norm_num)).1
  norm_num [powerPart, Fin.sum_univ_succ, powerCoeff, sigma, order] at h₀ h₁ h₂ h₃ h₄ h₅ ⊢
  have u₈ : 0 ≤ (r^8)⁻¹ := by positivity
  have u₁₀ : 0 ≤ (r^10)⁻¹ := by positivity
  have u₁₂ : 0 ≤ (r^12)⁻¹ := by positivity
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,u₈,u₁₀,u₁₂]

private theorem lag_coeff_abs : (∑ j : Fin 41, |lagCoeff j|) ≤ 100 := by
  norm_num [Fin.sum_univ_succ, lagCoeff]

/-- A polynomial estimate with half of the Gaussian decay left over. -/
private theorem gaussian_abs (r : ℝ) (hr : 1000 ≤ r) (j : Fin 41) :
    100 * |laguerrePoly j (2*Real.pi*r^2) * Real.exp (-Real.pi*r^2)| ≤
      r⁻¹^10 * Real.exp (-(Real.pi*r^2/2)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r^2 := by nlinarith [sq_nonneg (r-1)]
  have hx : 3 + 2*Real.pi*r^2 ≤ 11*r^2 := by
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg r)]
  have hl := (laguerre_abs j _ _ (by positivity) hx).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ 11*r^2) (show j.val ≤ 40 by omega))
  have hc : 100*(11:ℝ)^40 * (100:ℝ)^100 ≤ r^110 :=
    (by norm_num : 100*(11:ℝ)^40 * (100:ℝ)^100 ≤ (1000:ℝ)^110).trans
      (pow_le_pow_left₀ (by norm_num) hr _)
  have hpoly : 100 * |laguerrePoly j (2*Real.pi*r^2)| * r^10 ≤ Real.exp (Real.pi*r^2/2) := by
    calc
      _ ≤ 100 * (11*r^2)^40 * r^10 := by gcongr
      _ ≤ (r^2/100)^100 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        calc
          _ = (100*11^40 * (100:ℝ)^100) * r^90 := by ring
          _ ≤ r^110 * r^90 := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by ring
      _ ≤ (Real.exp (r^2/100))^100 := pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (r^2/100)]) _
      _ = Real.exp (r^2) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg r)])
  have hxexp : -Real.pi*r^2 = -(Real.pi*r^2/2) + -(Real.pi*r^2/2) := by ring
  rw [abs_mul, abs_of_pos (Real.exp_pos _), hxexp, Real.exp_add]
  rw [← mul_assoc, ← mul_assoc, mul_le_mul_iff_left₀ (Real.exp_pos _),
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_pow,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hpoly

private theorem gaussian_sum (r : ℝ) (hr : 1000 ≤ r) (sign : Fin 41 → ℝ)
    (hs : ∀ j, |sign j| ≤ 1) :
    |∑ j, sign j * (lagCoeff j : ℝ) *
      (laguerrePoly j (2*Real.pi*r^2) * Real.exp (-Real.pi*r^2))| ≤
      r⁻¹^10 * Real.exp (-(Real.pi*r^2/2)) := by
  let B := r⁻¹^10 * Real.exp (-(Real.pi*r^2/2))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsum : (∑ j : Fin 41, |(lagCoeff j : ℝ)|) ≤ 100 := by exact_mod_cast lag_coeff_abs
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j : Fin 41, |(lagCoeff j : ℝ)| * (B/100) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      apply mul_le_mul _ _ (abs_nonneg _) (abs_nonneg _)
      · simpa using mul_le_mul_of_nonneg_right (hs j) (abs_nonneg (lagCoeff j : ℝ))
      · dsimp [B]
        linarith only [gaussian_abs r hr j]
    _ = (∑ j : Fin 41, |(lagCoeff j : ℝ)|) * (B/100) := (Finset.sum_mul ..).symm
    _ ≤ 100 * (B/100) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by dsimp [B]; ring

theorem long_range_lj_dominance (r : ℝ) (hr : 1000 ≤ r) : f40Rat r ≤ ljPotential r := by
  have hr0 : 0 < r := by linarith
  have hi : r⁻¹ ≤ (1000:ℝ)⁻¹ := inv_anti₀ (by norm_num) hr
  have h2 := pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hi 2
  have h10 : r⁻¹^10 ≤ r⁻¹^8 / 1000000 := by
    calc
      _ = r⁻¹^8 * r⁻¹^2 := by ring
      _ ≤ r⁻¹^8 * ((1000:ℝ)⁻¹)^2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have he : Real.exp (-(Real.pi*r^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))
  have hg : |lagPart r| ≤ r⁻¹^10 := by
    simpa [lagPart] using (gaussian_sum r hr (fun _ => 1) (by simp)).trans
      (mul_le_of_le_one_right (by positivity) he)
  unfold f40Rat ljPotential
  linarith [power_tail r hr0, le_abs_self (lagPart r), show 0 ≤ r⁻¹^8 by positivity]


/-- Schläfli's real integral for the modified Bessel function of the second kind
at positive argument and integer order. -/
def besselK (ν : ℕ) (z : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh ((ν : ℝ)*t)

private theorem cosh_le_exp_nonneg (x : ℝ) (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]

private theorem bessel_majorant (ν : ℕ) (hν : ν ≤ 5) (z t : ℝ) (hz : 6 ≤ z) (ht : 0 ≤ t) :
    Real.exp (-z * Real.cosh t) * Real.cosh ((ν : ℝ)*t) ≤
      Real.exp (6-z) * Real.exp (-t) := by
  have htc : t ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    nlinarith [Real.quadratic_le_exp_of_nonneg ht, Real.exp_pos (-t), sq_nonneg (t-1)]
  have hν' : (ν : ℝ) ≤ 5 := by exact_mod_cast hν
  apply (mul_le_mul_of_nonneg_left (cosh_le_exp_nonneg _ (by positivity)) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (Real.one_le_cosh t)),
    mul_le_mul_of_nonneg_right hν' ht]

private theorem bessel_integrable (ν : ℕ) (hν : ν ≤ 5) (z : ℝ) (hz : 6 ≤ z) :
    IntegrableOn (fun t => Real.exp (-z * Real.cosh t) * Real.cosh ((ν : ℝ)*t)) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (Real.exp (6-z))).mono'
    (show Continuous (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.cosh ((ν : ℝ)*t))
      by fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)]
  exact bessel_majorant ν hν z t hz (le_of_lt ht)

theorem besselK_exp_bounds (ν : ℕ) (hν : ν ≤ 5) (z : ℝ) (hz : 6 ≤ z) :
    (1/10) * Real.exp (-(10/9)*z) ≤ besselK ν z ∧ besselK ν z ≤ Real.exp (6-z) := by
  let g := fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.cosh ((ν : ℝ)*t)
  have hi : IntegrableOn g (Ioi 0) := bessel_integrable ν hν z hz
  have hs : Ioc (0:ℝ) (1/10) ⊆ Ioi 0 := fun _ h => h.1
  constructor
  · calc
      _ = ∫ _ : ℝ in Ioc 0 (1/10), Real.exp (-(10/9)*z) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), sub_zero, smul_eq_mul]
      _ ≤ ∫ t in Ioc 0 (1/10), g t := by
        apply setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hs) measurableSet_Ioc
        intro t ht
        have hc : Real.cosh t ≤ 10/9 := by
          calc
            _ ≤ Real.exp t := cosh_le_exp_nonneg _ ht.1.le
            _ ≤ Real.exp (1/10) := Real.exp_le_exp.mpr ht.2
            _ ≤ _ := by convert Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num) using 1
                        norm_num
        exact (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ z by linarith)] :
          -(10/9)*z ≤ -z*Real.cosh t)).trans
          (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh _))
      _ ≤ besselK ν z := setIntegral_mono_set hi
        (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
        hs.eventuallySubset
  · calc
      _ ≤ ∫ t : ℝ in Ioi 0, Real.exp (6-z) * Real.exp (-t) :=
        setIntegral_mono_on hi ((integrableOn_exp_neg_Ioi 0).const_mul _) measurableSet_Ioi
          (fun t ht => bessel_majorant ν hν z t hz (le_of_lt ht))
      _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- Uniform comparison for any two positive arguments in the tail, including
arbitrarily close scales. The slowest Bessel term may have order five. -/
theorem besselK_separated_scales (ν : ℕ) (hν : ν ≤ 5) (a b : ℝ) (ha : 6 ≤ a) (hab : a ≤ b) :
    besselK ν b ≤ Real.exp (a-b) * besselK 5 a := by
  unfold besselK
  rw [← integral_const_mul]
  apply setIntegral_mono_on (bessel_integrable _ hν _ (ha.trans hab))
    ((bessel_integrable 5 (by decide) a ha).const_mul _) measurableSet_Ioi
  intro t ht
  have ht' : 0 ≤ t := le_of_lt ht
  have hc : Real.cosh ((ν : ℝ)*t) ≤ Real.cosh ((5 : ℕ) * t) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hν) ht'
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul _ hc (Real.cosh_pos _).le (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (Real.one_le_cosh t))]

/-- Explicit crossover for a positive term and a faster exponential remainder,
allowing a common nonnegative factor, for example a power of the frequency. -/
theorem dominant_positive_tail_nonneg (a b α μ k P lead rest : ℝ)
    (ha : 0 < a) (hgap : α < μ) (hP : 0 ≤ P) (hk : b/(a*(μ-α)) ≤ k)
    (hlead : a * Real.exp (-α*k) * P ≤ lead)
    (hrest : -(b * Real.exp (-μ*k) * P) ≤ rest) : 0 ≤ lead + rest := by
  have hb := (div_le_iff₀ (mul_pos ha (sub_pos.mpr hgap))).mp hk
  have hq : b / a ≤ Real.exp (-α*k - (-μ*k)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ ha]
    nlinarith only [hb, ha]
  rw [Real.exp_sub] at hq
  have he := (div_le_div_iff₀ ha (Real.exp_pos _)).mp hq
  linarith only [mul_le_mul_of_nonneg_right he hP, hlead, hrest]

/-- Positive-frequency amplitude 2 π^p σ^(p+1)/(p-1)!. -/
def hatAmplitude (p : ℕ) (σ : ℝ) : ℝ := 2*Real.pi^p*σ^(p+1)/(p-1).factorial

def powerSpectrumTerm (j : Fin 6) (k : ℝ) : ℝ :=
  let p := order j
  let σ : ℝ := sigma j
  if k = 0 then (powerCoeff j : ℝ) * (Real.pi * σ^2 / (p-1 : ℝ))
  else (powerCoeff j : ℝ) * hatAmplitude p σ * k^(p-1) * besselK (p-1) (2*Real.pi*σ*k)

def lagSpectrum (k : ℝ) : ℝ :=
  ∑ j, (-1 : ℝ)^j.val * (lagCoeff j : ℝ) *
    (laguerrePoly j (2*Real.pi*k^2) * Real.exp (-Real.pi*k^2))

/-- The explicit spectral formula, including its continuous-at-zero power-law values. -/
def fhat40Rat (k : ℝ) : ℝ := (∑ j, powerSpectrumTerm j k) + lagSpectrum k

private theorem amplitude_bounds (j : Fin 6) :
    |(powerCoeff j : ℝ) * hatAmplitude (order j) (sigma j)| ≤ 10^8 := by
  have h (n : ℕ) : Real.pi^n ≤ (4:ℝ)^n := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le n
  fin_cases j <;> norm_num [hatAmplitude, powerCoeff, sigma, order, Nat.factorial, abs_mul,
    abs_of_pos Real.pi_pos, abs_pow, abs_div] <;> linarith [h 3, h 4, h 6]

private theorem positive_amplitude :
    1 / 10000 ≤ (powerCoeff 4 : ℝ) * hatAmplitude (order 4) (sigma 4) := by
  norm_num [powerCoeff, hatAmplitude, order, sigma, Nat.factorial]
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) Real.pi_gt_three.le 6]

private theorem spectrum_term_tail (j : Fin 6) (hj : j ≠ 4) (k : ℝ) (hk : 1000 ≤ k) :
    -(10^8 * k^5 * Real.exp (6 - (39/25)*Real.pi*k)) ≤ powerSpectrumTerm j k := by
  have hk0 : 0 < k := by linarith
  have hσ : (39/50 : ℝ) ≤ sigma j := by
    fin_cases j <;> first | contradiction | norm_num [sigma] at *
  have hn : order j - 1 ≤ 5 := by fin_cases j <;> norm_num [order]
  have hz : 6 ≤ 2*Real.pi*(sigma j : ℝ)*k := by
    calc
      _ ≤ 2*3*(39/50:ℝ)*1000 := by norm_num
      _ ≤ _ := by
        gcongr
        exact Real.pi_gt_three.le
  obtain ⟨hlo, hup⟩ := besselK_exp_bounds (order j-1) hn _ hz
  have hb : 0 ≤ besselK (order j-1) (2*Real.pi*(sigma j : ℝ)*k) := (by positivity : 0 ≤ _ * Real.exp _) |>.trans hlo
  have hz' : Real.exp (6 - 2*Real.pi*(sigma j : ℝ)*k) ≤ Real.exp (6 - (39/25)*Real.pi*k) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hσ (mul_nonneg Real.pi_pos.le hk0.le)]
  unfold powerSpectrumTerm
  simp only [ite_eq_right hk0.ne']
  apply neg_le_of_abs_le
  rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (pow_nonneg hk0.le _)]
  exact mul_le_mul (mul_le_mul (amplitude_bounds j) (pow_le_pow_right₀ (by linarith) hn)
    (by positivity) (by positivity)) (hup.trans hz') hb (by positivity)

private theorem positive_term_tail (k : ℝ) (hk : 1000 ≤ k) :
    (1/100000) * k^5 * Real.exp (-(13/9)*Real.pi*k) ≤ powerSpectrumTerm 4 k := by
  have hk0 : 0 < k := by linarith
  have hz : 6 ≤ 2*Real.pi*(13/20)*k := by nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hk0.le]
  have hb := (besselK_exp_bounds 5 (by decide) _ hz).1
  rw [show -(13/9)*Real.pi*k = -(10/9)*(2*Real.pi*(13/20)*k) by ring]
  unfold powerSpectrumTerm
  simp only [ite_eq_right hk0.ne']
  change _ ≤ (powerCoeff 4 : ℝ) * hatAmplitude (order 4) (sigma 4) * k^5 *
    besselK 5 (2*Real.pi*((13/20 : ℚ) : ℝ)*k)
  push_cast
  calc
    _ = (1/10000*k^5) * ((1/10)*Real.exp (-(10/9)*(2*Real.pi*(13/20)*k))) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right positive_amplitude (by positivity)) hb
      (by positivity) (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/10000).trans positive_amplitude) (by positivity))



/-- The threshold covers the negative term of scale 39/50 as well as both
attractive scales. All coefficients and transforms in the conclusion are fixed. -/
theorem high_freq_positivity_criterion (k : ℝ) (hk : 1000 ≤ k) : 0 ≤ fhat40Rat k := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  let E := Real.exp (6-(39/25)*Real.pi*k)
  let D := Real.exp (-(13/9)*Real.pi*k)
  have hg : |lagSpectrum k| ≤ k^5 * E := by
    apply (gaussian_sum k hk (fun j => (-1 : ℝ)^j.val) (by simp)).trans
    have hi : k⁻¹^10 ≤ k^5 := (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk1)).trans
      (one_le_pow₀ hk1)
    apply mul_le_mul hi _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    have hq : (39/25)*k ≤ k^2/2 := by nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hk)]
    nlinarith [mul_le_mul_of_nonneg_left hq Real.pi_pos.le]
  have hc : (6*10^13 : ℝ) ≤ D/E := by
    dsimp [D,E]
    rw [← Real.exp_sub]
    calc
      _ ≤ (300:ℝ)^9 / (Nat.factorial 9 : ℝ) := by norm_num [Nat.factorial]
      _ ≤ Real.exp 300 := Real.pow_div_factorial_le_exp 300 (by norm_num) 9
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hk0.le])
  have hm := (le_div_iff₀ (Real.exp_pos _)).mp hc
  have hscale := mul_le_mul_of_nonneg_right hm (pow_nonneg hk0.le 5)
  have hs : 0 ≤ k^5*E := mul_nonneg (pow_nonneg hk0.le _) (Real.exp_pos _).le
  have hp : (1/100000)*k^5*D ≤ powerSpectrumTerm 4 k := positive_term_tail k hk
  have ht (j : Fin 6) (hj : j ≠ 4) : -(10^8*k^5*E) ≤ powerSpectrumTerm j k :=
    spectrum_term_tail j hj k hk
  unfold fhat40Rat
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change 0 ≤ powerSpectrumTerm 0 k + (powerSpectrumTerm 1 k + (powerSpectrumTerm 2 k +
    (powerSpectrumTerm 3 k + (powerSpectrumTerm 4 k + powerSpectrumTerm 5 k)))) + lagSpectrum k
  linarith only [hscale, hp, neg_le_of_abs_le hg, hs, ht 0 (by decide), ht 1 (by decide),
    ht 2 (by decide), ht 3 (by decide), ht 5 (by decide)]

/-- Bochner soundness for this fixed pair of radial formulas. The hypotheses
identify the inverse transform and isolate the two compact interval checks. -/
theorem lj2d_explicit_f40_global_lower_bound {N : ℕ} (hN : 0 < N) (X : Fin N → Point2)
    (hX : CollisionFree X)
    (hinv : ∀ x : Point2, f40Rat ‖x‖ =
      ∫ ξ : Point2, fhat40Rat ‖ξ‖ * Real.cos (2*Real.pi*inner ℝ x ξ))
    (hrMid : ∀ r : ℝ, 1/20 < r → r < 1000 → f40Rat r ≤ ljPotential r)
    (hkMid : ∀ k : ℝ, 0 ≤ k → k < 1000 → 0 ≤ fhat40Rat k) :
    -(1/2 : ℝ) * f40Rat 0 ≤ ljEnergy X / N := by
  have hmass : (∫ ξ : Point2, fhat40Rat ‖ξ‖) = f40Rat 0 := by simpa using (hinv 0).symm
  have hint : Integrable (fun ξ : Point2 => fhat40Rat ‖ξ‖) := Integrable.of_integral_ne_zero (by
    rw [hmass, f40_zero_value]
    norm_num)
  simpa only [norm_zero] using bochner_lj_lower_bound hN X hX
    (fun x => f40Rat ‖x‖) (fun ξ => fhat40Rat ‖ξ‖) hint (by
      intro ξ
      rcases lt_or_ge ‖ξ‖ 1000 with h | h
      · exact hkMid _ (norm_nonneg _) h
      · exact high_freq_positivity_criterion _ h) hinv (by
        intro x hx
        rcases le_or_gt ‖x‖ (1/20) with hs | hs
        · exact (short_range_lj_dominance _ (norm_pos_iff.mpr hx) hs).1
        rcases lt_or_ge ‖x‖ 1000 with hl | hl
        · exact hrMid _ hs hl
        · exact long_range_lj_dominance _ hl)

end LJ2DExplicitCertSoundness
