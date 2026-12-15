import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped BigOperators Polynomial

noncomputable section

namespace LJ1DExactZeroGap

def CollisionFree1D {N : ℕ} (X : Fin N → ℝ) : Prop :=
  ∀ i j, i ≠ j → X i ≠ X j

def ljPotential1D (r : ℝ) : ℝ := r⁻¹ ^ 12 - 2 * r⁻¹ ^ 6

def ljEnergy1D {N : ℕ} (X : Fin N → ℝ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
    ljPotential1D |X p.1 - X p.2|

private theorem cosine_sum_nonneg {N : ℕ} (t : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, Real.cos (t i - t j) := by
  simpa only [Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    using add_nonneg (sq_nonneg (∑ i, Real.cos (t i))) (sq_nonneg (∑ i, Real.sin (t i)))

private theorem positive_pair_sum {N : ℕ} (Y : Fin N → ℝ) (f fhat : ℝ → ℝ)
    (hi : Integrable fhat) (hpos : ∀ k, 0 ≤ fhat k)
    (hinv : ∀ x, f x = ∫ k, fhat k * Real.cos (2 * Real.pi * x * k)) :
    0 ≤ ∑ i, ∑ j, f (Y i - Y j) := by
  have hint (i j : Fin N) :
      Integrable (fun k => fhat k * Real.cos (2 * Real.pi * (Y i - Y j) * k)) :=
    hi.mul_bdd (c := 1) (by fun_prop)
      (Filter.Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  simp_rw [hinv]
  simp_rw [← integral_finsetSum _ fun j _ => hint _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  apply integral_nonneg
  intro k
  simp only [← Finset.mul_sum, mul_sub, sub_mul]
  exact mul_nonneg (hpos k) (cosine_sum_nonneg (fun i => 2 * Real.pi * Y i * k))

/-- Distances in the inverse transform are measured in units of the positive length `a`. -/
theorem bochner_1d_lj_lower_bound_rescaled {N : ℕ} (hN : 0 < N) (X : Fin N → ℝ)
    (hX : CollisionFree1D X) (a : ℝ) (ha : 0 < a) (f fhat : ℝ → ℝ)
    (hi : Integrable fhat) (hpos : ∀ k, 0 ≤ fhat k)
    (hinv : ∀ x, f x = ∫ k, fhat k * Real.cos (2 * Real.pi * x * k))
    (hminor : ∀ x ≠ 0, f x ≤ ljPotential1D (a * |x|)) :
    -(1 / 2 : ℝ) * f 0 ≤ ljEnergy1D X / N := by
  let Y (i : Fin N) := X i / a
  let pair (i j : Fin N) := if i < j then ljPotential1D |X i - X j| else 0
  have he : ljEnergy1D X = ∑ i, ∑ j, pair i j := by
    simp only [ljEnergy1D, Finset.sum_filter, Fintype.sum_prod_type, pair]
  have hb (i j : Fin N) :
      f (Y i - Y j) ≤ pair i j + pair j i + (if i = j then f 0 else 0) := by
    by_cases hij : i = j
    · subst j; simp [pair]
    have hdiff : X i - X j ≠ 0 := sub_ne_zero.mpr (hX i j hij)
    have hm := hminor ((X i - X j) / a) (div_ne_zero hdiff ha.ne')
    rw [abs_div, abs_of_pos ha, show a * (|X i - X j| / a) = |X i - X j| by field_simp] at hm
    rw [show Y i - Y j = (X i - X j) / a by simp [Y, sub_div]]
    rcases lt_or_gt_of_ne hij with h | h
    · simpa [pair, h, h.not_gt, hij] using hm
    · simpa [pair, h, h.not_gt, hij, abs_sub_comm (X j) (X i)] using hm
  have hs := (positive_pair_sum Y f fhat hi hpos hinv).trans
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j)
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun i j => pair j i), ← he] at hs
  simp at hs
  apply (le_div_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
  linarith

theorem bochner_1d_lj_lower_bound {N : ℕ} (hN : 0 < N) (X : Fin N → ℝ)
    (hX : CollisionFree1D X) (f fhat : ℝ → ℝ) (hi : Integrable fhat)
    (hpos : ∀ k, 0 ≤ fhat k)
    (hinv : ∀ x, f x = ∫ k, fhat k * Real.cos (2 * Real.pi * x * k))
    (hminor : ∀ x ≠ 0, f x ≤ ljPotential1D |x|) :
    -(1 / 2 : ℝ) * f 0 ≤ ljEnergy1D X / N :=
  bochner_1d_lj_lower_bound_rescaled hN X hX 1 one_pos f fhat hi hpos hinv
    (by simpa using hminor)

def eZ_exact : ℝ := -(715 : ℝ) / 691

/-- Positive even zeta values, in Mathlib's convention that the zeroth summand is zero. -/
def zetaEven (s : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ s

private theorem bernoulliPrime5 : bernoulli' 5 = 0 := by
  exact bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem bernoulliPrime6 : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulliPrime5]

private theorem bernoulliPrime7 : bernoulli' 7 = 0 := by
  exact bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem bernoulliPrime8 : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulliPrime5, bernoulliPrime6, bernoulliPrime7]

private theorem bernoulliPrime9 : bernoulli' 9 = 0 := by
  exact bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem bernoulliPrime10 : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulliPrime5, bernoulliPrime6,
    bernoulliPrime7, bernoulliPrime8, bernoulliPrime9]

private theorem bernoulliPrime11 : bernoulli' 11 = 0 := by
  exact bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem bernoulliPrime12 : bernoulli' 12 = -691 / 2730 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulliPrime5, bernoulliPrime6,
    bernoulliPrime7, bernoulliPrime8, bernoulliPrime9, bernoulliPrime10, bernoulliPrime11]

private theorem bernoulliPrime13 : bernoulli' 13 = 0 := by
  exact bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem bernoulli6 : bernoulli 6 = 1 / 42 := by norm_num [bernoulli, bernoulliPrime6]
private theorem bernoulli10 : bernoulli 10 = 5 / 66 := by norm_num [bernoulli, bernoulliPrime10]
private theorem bernoulli12 : bernoulli 12 = -691 / 2730 := by norm_num [bernoulli, bernoulliPrime12]

theorem zetaEven_four : zetaEven 4 = Real.pi^4 / 90 := hasSum_zeta_four.tsum_eq

theorem zetaEven_six : zetaEven 6 = Real.pi^6 / 945 := by
  rw [zetaEven, (hasSum_zeta_nat (k := 3) (by decide)).tsum_eq]
  norm_num [Nat.factorial, bernoulli6]; ring

theorem zetaEven_ten : zetaEven 10 = Real.pi^10 / 93555 := by
  rw [zetaEven, (hasSum_zeta_nat (k := 5) (by decide)).tsum_eq]
  norm_num [Nat.factorial, bernoulli10]; ring

theorem zetaEven_twelve : zetaEven 12 = 691 * Real.pi^12 / 638512875 := by
  rw [zetaEven, (hasSum_zeta_nat (k := 6) (by decide)).tsum_eq]
  norm_num [Nat.factorial, bernoulli12]; ring

/-- Inverse sixth power of the equilibrium spacing. -/
def latticeInverseSixth : ℝ := zetaEven 6 / zetaEven 12

theorem latticeInverseSixth_exact : latticeInverseSixth = 675675 / (691 * Real.pi^6) := by
  rw [latticeInverseSixth, zetaEven_six, zetaEven_twelve]
  field_simp [Real.pi_ne_zero]
  ring

def latticeSpacing : ℝ := (zetaEven 12 / zetaEven 6) ^ (1 / 6 : ℝ)

theorem latticeSpacing_pos : 0 < latticeSpacing := by
  unfold latticeSpacing
  rw [zetaEven_six, zetaEven_twelve]
  positivity

theorem latticeSpacing_inv_pow_six : (latticeSpacing⁻¹)^6 = latticeInverseSixth := by
  have h : 0 ≤ zetaEven 12 / zetaEven 6 := by rw [zetaEven_twelve, zetaEven_six]; positivity
  rw [inv_pow, latticeSpacing, ← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num [latticeInverseSixth]

theorem eZ_exact_eq_zeta : eZ_exact = -(zetaEven 6)^2 / zetaEven 12 := by
  rw [eZ_exact, zetaEven_six, zetaEven_twelve]
  field_simp [Real.pi_ne_zero]
  ring

/-- Energy per particle of the full integer lattice. In one dimension the two
orientations cancel the pair-counting factor of one half. Index zero contributes zero
under the totalized inverse and can equivalently be omitted. -/
theorem lattice_energy_hasSum :
    HasSum (fun n : ℕ => ljPotential1D (latticeSpacing * n)) eZ_exact := by
  have h6 := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 6)).hasSum
  have h12 := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 12)).hasSum
  change HasSum _ (zetaEven 6) at h6
  change HasSum _ (zetaEven 12) at h12
  have he := (h12.mul_left (latticeInverseSixth^2)).sub (h6.mul_left (2*latticeInverseSixth))
  have hval : latticeInverseSixth^2 * zetaEven 12 - 2*latticeInverseSixth * zetaEven 6 =
      eZ_exact := by
    rw [latticeInverseSixth, eZ_exact_eq_zeta, zetaEven_twelve]
    field_simp [Real.pi_ne_zero]
    ring
  rw [← hval]
  apply he.congr_fun
  intro n
  have ha : (latticeSpacing⁻¹)^12 = latticeInverseSixth^2 := by
    rw [← latticeSpacing_inv_pow_six, ← pow_mul]
  rw [ljPotential1D, mul_inv, mul_pow, mul_pow, ha, latticeSpacing_inv_pow_six]
  simp only [one_div, inv_pow]
  ring

/-- Coefficient of the oscillatory fourth-order contribution with the factor
`sin (πx)^2 / (π^2 x^4)` taken out. -/
def asymptoticC4 : ℝ :=
  2 * (6 * latticeInverseSixth * zetaEven 4 - 9 * latticeInverseSixth^2 * zetaEven 10)

theorem asymptotic_C4_exact : Real.pi^2 * asymptoticC4 = -25585560 / 477481 := by
  rw [asymptoticC4, latticeInverseSixth_exact, zetaEven_four, zetaEven_ten]
  field_simp [Real.pi_ne_zero]
  ring

theorem asymptotic_C4_neg : asymptoticC4 < 0 := by
  have h : Real.pi^2 * asymptoticC4 < 0 := by rw [asymptotic_C4_exact]; norm_num
  exact neg_of_mul_neg_right h (sq_nonneg _)

/-- Numerator common to the rational polynomial and its real evaluation. -/
private def numerator {R : Type*} [CommRing R] (k : R) : R :=
  732*k^2 - 568*k^3 - 4765*k^4 + 9913*k^5 - 5624*k^6 - 1648*k^7 +
  2145*k^8 + 715*k^9 - 1430*k^10 + 650*k^11 - 130*k^12 + 10*k^13

def fHat1DRationalPoly : ℚ[X] := Polynomial.C (30030 / 477481) * numerator Polynomial.X

def fHat1DPoly (k : ℝ) : ℝ := (30030 / 477481) * numerator k

theorem fHat1DRationalPoly_natDegree : fHat1DRationalPoly.natDegree = 13 := by
  unfold fHat1DRationalPoly numerator
  compute_degree!

theorem fHat1DRationalPoly_eval (k : ℝ) :
    fHat1DRationalPoly.eval₂ (algebraMap ℚ ℝ) k = fHat1DPoly k := by
  simp [fHat1DRationalPoly, fHat1DPoly, numerator, Polynomial.eval₂_mul,
    Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow]

private def factorNumerator {R : Type*} [CommRing R] (k : R) : R :=
  732 + 1628*k - 2077*k^2 - 470*k^3 + 825*k^4 + 160*k^5 - 320*k^6 + 100*k^7 - 10*k^8

def Q8RationalPoly : ℚ[X] := Polynomial.C (30030 / 477481) * factorNumerator Polynomial.X

def Q8 (k : ℝ) : ℝ := (30030 / 477481) * factorNumerator k

theorem Q8RationalPoly_natDegree : Q8RationalPoly.natDegree = 8 := by
  unfold Q8RationalPoly factorNumerator
  compute_degree!

theorem Q8RationalPoly_eval (k : ℝ) :
    Q8RationalPoly.eval₂ (algebraMap ℚ ℝ) k = Q8 k := by
  simp [Q8RationalPoly, Q8, factorNumerator, Polynomial.eval₂_mul,
    Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow]

private theorem bernoulli_spectrum (k : ℝ) :
    fHat1DPoly k =
      (1-k) * (1430/691 -
        (675675/691)^2 * 2^12 / (Nat.factorial 12 : ℝ) * bernoulliFun 12 k -
        (2 * (675675/691)) * 2^6 / (Nat.factorial 6 : ℝ) * bernoulliFun 6 k) -
      12 * (675675/691)^2 * 2^12 / (Nat.factorial 13 : ℝ) * bernoulliFun 13 k -
      6 * (2 * (675675/691)) * 2^6 / (Nat.factorial 7 : ℝ) * bernoulliFun 7 k := by
  norm_num [fHat1DPoly, numerator, bernoulliFun, Polynomial.bernoulli, Finset.sum_range_succ,
    Nat.factorial, Nat.choose, bernoulli, bernoulliPrime5, bernoulliPrime6, bernoulliPrime7,
    bernoulliPrime8, bernoulliPrime9, bernoulliPrime10, bernoulliPrime11, bernoulliPrime12,
    bernoulliPrime13]
  ring

/-- Bernoulli form of the spectrum before cancellation of the powers of π. -/
theorem fHat1DPoly_eq_bernoulli (k : ℝ) :
    fHat1DPoly k =
      (1-k) * (-2 * eZ_exact -
        latticeInverseSixth^2 * (2*Real.pi)^12 / (Nat.factorial 12 : ℝ) * bernoulliFun 12 k -
        (2*latticeInverseSixth) * (2*Real.pi)^6 / (Nat.factorial 6 : ℝ) * bernoulliFun 6 k) -
      (1/Real.pi) * (12*latticeInverseSixth^2 * (2*Real.pi)^13 / (2*(Nat.factorial 13 : ℝ)) *
        bernoulliFun 13 k +
        6*(2*latticeInverseSixth) * (2*Real.pi)^7 / (2*(Nat.factorial 7 : ℝ)) *
        bernoulliFun 7 k) := by
  rw [bernoulli_spectrum, latticeInverseSixth_exact, eZ_exact]
  norm_num [Nat.factorial]
  field_simp [Real.pi_ne_zero]
  ring

theorem fHat1DPoly_factored (k : ℝ) : fHat1DPoly k = k^2 * (1-k)^3 * Q8 k := by
  unfold fHat1DPoly numerator Q8 factorNumerator
  ring

/-- A positive constant and the Bernstein expansion of the remainder. -/
theorem Q8_pos_on_unit_interval (k : ℝ) (hk : k ∈ Icc 0 1) : 0 < Q8 k := by
  have hk' := hk.1
  have hu : 0 ≤ 1-k := sub_nonneg.mpr hk.2
  have hex : Q8 k = (30030 / 477481) *
        (568 + 164*(1-k)^8 + 2940*k*(1-k)^7 + 13911*k^2*(1-k)^6 +
         30440*k^3*(1-k)^5 + 35780*k^4*(1-k)^4 + 23384*k^5*(1-k)^3 +
         8035*k^6*(1-k)^2 + 1136*k^7*(1-k)) := by unfold Q8 factorNumerator; ring
  rw [hex]
  positivity

theorem fHat1DPoly_nonneg_on_unit_interval (k : ℝ) (hk : k ∈ Icc 0 1) :
    0 ≤ fHat1DPoly k := by
  rw [fHat1DPoly_factored]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr hk.2) _))
    (Q8_pos_on_unit_interval k hk).le

theorem fHat1DPoly_pos_on_open_interval (k : ℝ) (hk : k ∈ Ioo 0 1) : 0 < fHat1DPoly k := by
  rw [fHat1DPoly_factored]
  exact mul_pos (mul_pos (pow_pos hk.1 _) (pow_pos (sub_pos.mpr hk.2) _))
    (Q8_pos_on_unit_interval k ⟨hk.1.le, hk.2.le⟩)

@[simp] theorem fHat1DPoly_zero : fHat1DPoly 0 = 0 := by simp [fHat1DPoly_factored]
@[simp] theorem fHat1DPoly_one : fHat1DPoly 1 = 0 := by simp [fHat1DPoly_factored]

private theorem continuous_poly : Continuous fHat1DPoly := by unfold fHat1DPoly numerator; fun_prop

theorem fHat1DPoly_half_integral : (∫ k in (0 : ℝ)..1, fHat1DPoly k) = 715 / 691 := by
  unfold fHat1DPoly numerator
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
     intervalIntegral.integral_sub, integral_pow]
  norm_num

private theorem integral_even_unit (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ k in (-1 : ℝ)..1, g |k|) = 2 * ∫ k in (0 : ℝ)..1, g k := by
  have hc : Continuous (fun k : ℝ => g |k|) := hg.comp continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)]
  have hr : (∫ k in (0 : ℝ)..1, g |k|) = ∫ k in (0 : ℝ)..1, g k := by
    apply intervalIntegral.integral_congr
    intro k hk
    rw [uIcc_of_le zero_le_one] at hk
    exact congrArg g (abs_of_nonneg hk.1)
  have hl := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun k => g |k|)
  simp only [abs_neg, neg_zero] at hl
  rw [← hl, hr, two_mul]

theorem fHat1D_integral_eq_c0 :
    (∫ k in (-1 : ℝ)..1, fHat1DPoly |k|) = 2 * (∫ k in (0 : ℝ)..1, fHat1DPoly k) ∧
    2 * (∫ k in (0 : ℝ)..1, fHat1DPoly k) = 1430 / 691 ∧
    (1430 / 691 : ℝ) = -2 * eZ_exact := by
  refine ⟨integral_even_unit _ continuous_poly, ?_, ?_⟩ <;>
    norm_num [fHat1DPoly_half_integral, eZ_exact]

def fHat1D (k : ℝ) : ℝ := if |k| ≤ 1 then fHat1DPoly |k| else 0

def F1D (x : ℝ) : ℝ := ∫ k, fHat1D k * Real.cos (2 * Real.pi * x * k)

private theorem fHat1D_indicator :
    fHat1D = (Icc (-1 : ℝ) 1).indicator (fun k => fHat1DPoly |k|) := by
  funext k
  simp only [fHat1D, indicator, mem_Icc, abs_le]

theorem fHat1D_even (k : ℝ) : fHat1D (-k) = fHat1D k := by simp [fHat1D]

theorem fHat1D_zero_of_one_le_abs (k : ℝ) (hk : 1 ≤ |k|) : fHat1D k = 0 := by
  rcases hk.eq_or_lt with h | h
  · simp [fHat1D, ← h]
  · simp [fHat1D, not_le.mpr h]

theorem fHat1D_tsupport_subset : tsupport fHat1D ⊆ Icc (-1 : ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro k hk
  by_contra h
  exact hk (fHat1D_zero_of_one_le_abs k (le_of_lt (not_le.mp (fun hle => h (abs_le.mp hle)))))

theorem fHat1D_integrable : Integrable fHat1D := by
  rw [fHat1D_indicator, integrable_indicator_iff measurableSet_Icc]
  exact (continuous_poly.comp continuous_abs).continuousOn.integrableOn_compact isCompact_Icc

theorem fHat1D_nonneg (k : ℝ) : 0 ≤ fHat1D k := by
  unfold fHat1D
  split_ifs with h
  · exact fHat1DPoly_nonneg_on_unit_interval _ ⟨abs_nonneg _, h⟩
  · exact le_rfl

theorem F1D_zero : F1D 0 = 1430 / 691 := by
  simp only [F1D, mul_zero, zero_mul, Real.cos_zero, mul_one, fHat1D_indicator,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact fHat1D_integral_eq_c0.1.trans fHat1D_integral_eq_c0.2.1

/-- Finite, collision-free configurations have the exact lattice lower bound whenever
the inverse cosine transform satisfies the stated pointwise primal minorant. -/
theorem lj1d_exact_zero_gap_of_primal_minorant (a1 : ℝ) (ha1 : 0 < a1)
    (hminor : ∀ x ≠ 0, F1D x ≤ ljPotential1D (a1 * |x|))
    {N : ℕ} (hN : 0 < N) (X : Fin N → ℝ) (hX : CollisionFree1D X) :
    -(715 : ℝ) / 691 ≤ ljEnergy1D X / N := by
  have h := bochner_1d_lj_lower_bound_rescaled hN X hX a1 ha1 F1D fHat1D
    fHat1D_integrable fHat1D_nonneg (fun _ => rfl) hminor
  rwa [F1D_zero, show -(1 / 2 : ℝ) * (1430 / 691) = -715 / 691 by norm_num] at h

/-- Endpoint evaluation of the even, compactly supported inverse transform. -/
private theorem F1D_interval (x : ℝ) :
    F1D x = 2 * ∫ k in (0 : ℝ)..1, fHat1DPoly k * Real.cos (2 * Real.pi * x * k) := by
  let t := 2 * Real.pi * x
  let g (k : ℝ) := fHat1DPoly k * Real.cos (t * k)
  have hid : (fun k => fHat1D k * Real.cos (t * k)) =
      (Icc (-1 : ℝ) 1).indicator (fun k => g |k|) := by
    funext k
    by_cases hk : |k| ≤ 1
    · rw [indicator_of_mem (show k ∈ Icc (-1 : ℝ) 1 from abs_le.mp hk)]
      simp only [fHat1D, hk, ite_true]
      dsimp [g]
      rcases le_total 0 k with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
    · rw [indicator_of_notMem (show k ∉ Icc (-1 : ℝ) 1 from fun h => hk (abs_le.mpr h))]
      simp [fHat1D, hk]
  change (∫ k, fHat1D k * Real.cos (t*k)) = _
  rw [hid, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  apply integral_even_unit g
  exact continuous_poly.mul (by fun_prop)

private def moment (g : ℝ → ℝ) (n : ℕ) := ∫ k in (0 : ℝ)..1, k^n * g k

private theorem moment_ibp (g h : ℝ → ℝ) (c : ℝ) (hc : Continuous h)
    (hd : ∀ k, HasDerivAt g (h k * c) k) (n : ℕ) :
    moment h n * c = g 1 - (0 : ℝ)^n * g 0 - n * moment g (n-1) := by
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (u := fun k => k^n) (v := g) (u' := fun k => (n : ℝ) * k^(n-1))
    (v' := fun k => h k * c) (by fun_prop)
    (continuous_iff_continuousAt.mpr (fun k => (hd k).continuousAt)).continuousOn
    (fun k _ => hasDerivAt_pow n k) (fun k _ => hd k)
    ((by fun_prop : Continuous (fun k : ℝ => (n : ℝ) * k^(n-1))).intervalIntegrable ..)
    ((hc.mul continuous_const).intervalIntegrable ..)
  calc
    _ = ∫ k in (0 : ℝ)..1, k^n * (h k * c) := by
      simp only [moment, ← mul_assoc, intervalIntegral.integral_mul_const]
    _ = _ := he
    _ = _ := by simp only [moment, one_pow, one_mul, mul_assoc, intervalIntegral.integral_const_mul]

private def cm (t : ℝ) (n : ℕ) := moment (fun k => Real.cos (t*k)) n
private def sm (t : ℝ) (n : ℕ) := moment (fun k => Real.sin (t*k)) n

private theorem cos_recurrence {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    cm t n = (Real.sin t - n * sm t (n-1)) * t⁻¹ := by
  have h := moment_ibp (fun k => Real.sin (t*k)) (fun k => Real.cos (t*k)) t
    (by fun_prop) (fun k => by simpa using ((hasDerivAt_id k).const_mul t).sin) n
  simp only [mul_one, mul_zero, Real.sin_zero, sub_zero] at h
  exact (eq_div_iff ht).mpr h

private theorem sin_recurrence {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    sm t n = ((0 : ℝ)^n - Real.cos t + n * cm t (n-1)) * t⁻¹ := by
  have h := moment_ibp (fun k => Real.cos (t*k)) (fun k => Real.sin (t*k)) (-t)
    (by fun_prop) (fun k => by simpa using ((hasDerivAt_id k).const_mul t).cos) n
  simp only [mul_one, mul_zero, Real.cos_zero, mul_neg, cm, sm] at *
  rw [← div_eq_mul_inv, eq_div_iff ht]
  linarith

/-- The six positive terms arise from the odd derivatives at the band edge. -/
private def gapAmplitude (u : ℝ) : ℝ := 2882880 / 477481 *
  (142 + 8105*u^2 + 346080*u^4 + 10810800*u^6 + 216216000*u^8 + 2594592000*u^10)

def gapFactor (u : ℝ) : ℝ := u^4 * gapAmplitude u

private theorem cosine_integral_exact {t : ℝ} (ht : t ≠ 0) :
    2 * (∫ k in (0 : ℝ)..1, fHat1DPoly k * Real.cos (t*k)) =
      (675675*64/691)^2 * (t⁻¹)^12 - 2*(675675*64/691) * (t⁻¹)^6 -
      (1-Real.cos t)/2 * gapFactor t⁻¹ := by
  unfold fHat1DPoly numerator
  simp only [mul_assoc, add_mul, sub_mul]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, intervalIntegral.integral_sub]
  -- The zero moments terminate the two integration-by-parts recurrences.
  have hc : cm t 0 = Real.sin t * t⁻¹ := by simpa using cos_recurrence ht 0
  have hs : sm t 0 = (1 - Real.cos t) * t⁻¹ := by simpa using sin_recurrence ht 0
  have hc' (n : ℕ) : cm t (n+1) = (Real.sin t - (n+1) * sm t n) * t⁻¹ := by
    simpa using cos_recurrence ht (n+1)
  have hs' (n : ℕ) : sm t (n+1) = (-Real.cos t + (n+1) * cm t n) * t⁻¹ := by
    simpa using sin_recurrence ht (n+1)
  change 2 * (30030 / 477481 * (732*cm t 2 - 568*cm t 3 - 4765*cm t 4 +
    9913*cm t 5 - 5624*cm t 6 - 1648*cm t 7 + 2145*cm t 8 + 715*cm t 9 -
    1430*cm t 10 + 650*cm t 11 - 130*cm t 12 + 10*cm t 13)) = _
  simp only [hc', hs', hc, hs, gapFactor, gapAmplitude]
  ring

/-- Exact primal gap at every nonzero separation, including lattice contacts. -/
theorem F1D_gap_exact (x : ℝ) (hx : x ≠ 0) :
    ljPotential1D (latticeSpacing * |x|) - F1D x =
      Real.sin (Real.pi*x)^2 * gapFactor (2*Real.pi*x)⁻¹ := by
  let t := 2*Real.pi*x
  have ht : t ≠ 0 := by dsimp [t]; exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
  have hV : ljPotential1D (latticeSpacing * |x|) =
      (675675*64/691)^2 * (t⁻¹)^12 - 2*(675675*64/691) * (t⁻¹)^6 := by
    have h12 : (latticeSpacing⁻¹)^12 = latticeInverseSixth^2 := by
      rw [← latticeSpacing_inv_pow_six, ← pow_mul]
    rw [ljPotential1D, mul_inv, mul_pow, mul_pow, h12, latticeSpacing_inv_pow_six,
      inv_pow, inv_pow, Even.pow_abs (by decide : Even 12), Even.pow_abs (by decide : Even 6),
      latticeInverseSixth_exact]
    dsimp [t]
    field_simp [Real.pi_ne_zero, hx]
    ring
  rw [hV, F1D_interval, cosine_integral_exact ht]
  have hcos : Real.cos t = 1 - 2 * Real.sin (Real.pi*x)^2 := by
    dsimp [t]
    rw [mul_assoc, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi*x)]
  change _ - (_ - (1 - Real.cos t) / 2 * gapFactor t⁻¹) = _
  rw [hcos]
  ring

theorem F1D_primal_minorant (x : ℝ) (hx : x ≠ 0) :
    F1D x ≤ ljPotential1D (latticeSpacing * |x|) := by
  apply sub_nonneg.mp
  rw [F1D_gap_exact x hx, gapFactor, gapAmplitude]
  positivity

theorem F1D_interpolates_lattice (n : ℤ) (hn : n ≠ 0) :
    F1D n = ljPotential1D (latticeSpacing * |(n : ℝ)|) := by
  have h := F1D_gap_exact n (by exact_mod_cast hn)
  rw [mul_comm Real.pi, Real.sin_int_mul_pi] at h
  linarith

theorem F1D_hermite_contact (n : ℤ) (hn : n ≠ 0) :
    HasDerivAt (fun x => ljPotential1D (latticeSpacing * |x|) - F1D x) 0 (n : ℝ) := by
  have hx : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have ht : 2*Real.pi*(n : ℝ) ≠ 0 := mul_ne_zero (by positivity) hx
  have hd : DifferentiableAt ℝ (fun x : ℝ => gapFactor (2*Real.pi*x)⁻¹) (n : ℝ) := by
    unfold gapFactor gapAmplitude
    fun_prop (disch := assumption)
  have hs := (((hasDerivAt_id (n : ℝ)).const_mul Real.pi).sin).pow 2
  have h := hs.mul hd.hasDerivAt
  apply (h.congr_deriv (by simp [mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi])).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with x hne
  exact F1D_gap_exact x hne

theorem F1D_strict_minorant_off_lattice (x : ℝ) (h : ∀ n : ℤ, (n : ℝ) ≠ x) :
    F1D x < ljPotential1D (latticeSpacing * |x|) := by
  have hx : x ≠ 0 := by simpa [ne_comm] using h 0
  have hs : Real.sin (Real.pi*x) ≠ 0 := by
    intro hz
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hz
    rw [mul_comm Real.pi] at hn
    exact h n (mul_right_cancel₀ Real.pi_ne_zero hn)
  have ht : (2*Real.pi*x)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by positivity) hx)
  apply sub_pos.mp
  rw [F1D_gap_exact x hx]
  apply mul_pos (sq_pos_of_ne_zero hs)
  unfold gapFactor gapAmplitude
  positivity

open Filter Topology in
/-- An additive fourth-order expansion, valid even along sequences approaching lattice
contacts where the oscillatory coefficient vanishes. -/
theorem F1D_asymptotic_fourth_order :
    Tendsto (fun x : ℝ => x^4 * F1D x - asymptoticC4 / Real.pi^2 * Real.sin (Real.pi*x)^2)
      atTop (𝓝 0) := by
  let r := latticeInverseSixth
  let v (y : ℝ) := r^2 * y^8 - 2*r * y^2
  let w (y : ℝ) := (gapAmplitude ((2*Real.pi)⁻¹ * y) - gapAmplitude 0) / (2*Real.pi)^4
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hw : Continuous w := by dsimp [w, gapAmplitude]; fun_prop
  have hv0 : Tendsto (fun x : ℝ => v x⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, v] using (hv.tendsto 0).comp tendsto_inv_atTop_zero
  have hw0 : Tendsto (fun x : ℝ => w x⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, w] using (hw.tendsto 0).comp tendsto_inv_atTop_zero
  have hs : ∀ x : ℝ, |Real.sin (Real.pi*x)^2| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*x), sq_nonneg (Real.cos (Real.pi*x))]
  have hlim := hv0.sub (bdd_le_mul_tendsto_zero' 1 (Eventually.of_forall hs) hw0)
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hF : F1D x = ljPotential1D (latticeSpacing * |x|) -
      Real.sin (Real.pi*x)^2 * gapFactor (2*Real.pi*x)⁻¹ := by linarith [F1D_gap_exact x hx.ne']
  have ha : (latticeSpacing⁻¹)^12 = r^2 := by
    change (latticeSpacing⁻¹)^(6*2) = latticeInverseSixth^2
    rw [pow_mul, latticeSpacing_inv_pow_six]
  have hC : asymptoticC4 / Real.pi^2 = -gapAmplitude 0 / (2*Real.pi)^4 := by
    have h := asymptotic_C4_exact
    unfold gapAmplitude
    field_simp [Real.pi_ne_zero] at h ⊢
    nlinarith [congrArg (fun t : ℝ => t * Real.pi^2) h]
  change v x⁻¹ - Real.sin (Real.pi*x)^2 * w x⁻¹ = _
  rw [hF, hC, ljPotential1D, abs_of_pos hx, mul_inv, mul_pow, mul_pow, ha, latticeSpacing_inv_pow_six]
  dsimp only [v, w, r, gapFactor]
  simp only [mul_inv]
  field_simp [Real.pi_ne_zero, hx.ne']
  ring

/-- Unconditional lower bound after discharging the global pointwise minorant. -/
theorem lj1d_exact_lower_bound {N : ℕ} (hN : 0 < N) (X : Fin N → ℝ)
    (hX : CollisionFree1D X) : -(715 : ℝ) / 691 ≤ ljEnergy1D X / N :=
  lj1d_exact_zero_gap_of_primal_minorant latticeSpacing latticeSpacing_pos
    F1D_primal_minorant hN X hX

def latticeChain (N : ℕ) (i : Fin N) : ℝ := latticeSpacing * (i.val : ℝ)

theorem latticeChain_collisionFree (N : ℕ) : CollisionFree1D (latticeChain N) := by
  intro i j hij he
  apply hij
  apply Fin.ext
  exact_mod_cast (mul_left_cancel₀ latticeSpacing_pos.ne' he : (i.val : ℝ) = (j.val : ℝ))

private theorem latticeChain_energy (N : ℕ) :
    ljEnergy1D (latticeChain N) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (j+1), ljPotential1D (latticeSpacing * k) := by
  let v (n : ℕ) := ljPotential1D (latticeSpacing * n)
  have v0 : v 0 = 0 := by norm_num [v, ljPotential1D]
  have pair (i j : Fin N) :
      (if i < j then ljPotential1D |latticeChain N i - latticeChain N j| else 0) =
        v (j.val - i.val) := by
    by_cases h : i < j
    · have hij : i.val ≤ j.val := h.le
      simp only [h, ite_true, v, latticeChain, ← mul_sub, abs_mul, abs_of_pos latticeSpacing_pos,
        Nat.cast_sub hij]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))]
    · simp [h, Nat.sub_eq_zero_of_le (show j.val ≤ i.val from le_of_not_gt h), v0]
  have inner (j : Fin N) :
      (∑ i : Fin N, v (j.val - i.val)) = ∑ k ∈ Finset.range (j.val+1), v k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => v (j.val - i))]
    calc
      _ = ∑ i ∈ Finset.range (j.val+1), v (j.val - i) := by
        symm
        apply Finset.sum_subset (Finset.range_mono j.isLt)
        intro i _ hi
        have hji : j.val ≤ i := by simp at hi; omega
        rw [Nat.sub_eq_zero_of_le hji, v0]
      _ = _ := by simpa using Finset.sum_range_reflect v (j.val+1)
  simp only [ljEnergy1D, Finset.sum_filter, Fintype.sum_prod_type, pair]
  rw [Finset.sum_comm]
  simp_rw [inner]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range (j+1), v k) N

open Filter Topology in
/-- Sharpness on finite intervals of the equilibrium lattice. -/
theorem latticeChain_energy_per_particle_tendsto :
    Tendsto (fun N : ℕ => ljEnergy1D (latticeChain N) / N) atTop (𝓝 eZ_exact) := by
  have h := (lattice_energy_hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).cesaro
  simpa only [latticeChain_energy, div_eq_inv_mul, Function.comp_apply] using h

end LJ1DExactZeroGap
