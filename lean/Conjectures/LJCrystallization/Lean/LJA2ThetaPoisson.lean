import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Conjectures.LJCrystallization.Lean.LJ2DAnalyticBridgeAndUniqueness

/-!
The two successive one-dimensional Poisson transformations below are adapted from
OpenAI, openai/math, family 090, OAI/Analysis/Triangular/Energy/Theta.lean
(Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1).
The quadratic form, covolume and potential conventions here are those of the LJ modules.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Filter Asymptotics MeasureTheory Set
open scoped Topology
open LJBochnerKernel LJMod36AtomicCert LJ2DAnalyticBridgeAndUniqueness

namespace LJA2ThetaPoisson

private theorem intGaussian_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ)^2)) := by
  have h := (isLittleO_exp_neg_mul_sq_cocompact
    (show 0 < (a : ℂ).re from ha) (-2)).isBigO.comp_tendsto Int.tendsto_coe_cofinite
  have H : Summable (fun n : ℤ => Complex.exp (-(a : ℂ) * (n : ℂ)^2)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      (by simpa only [Function.comp_def, Complex.ofReal_intCast] using h)
  simpa [Complex.norm_exp, pow_two, Complex.mul_re, Complex.mul_im] using H.norm

private theorem real_Q_ge (m n : ℝ) : (m^2+n^2)/2 ≤ m^2+m*n+n^2 := by nlinarith [sq_nonneg (m+n)]

private theorem triangular_summable {c : ℂ} (hc : 0 < c.re) :
    Summable (fun p : ℤ × ℤ => Complex.exp (-Real.pi*c*
      ((p.1:ℂ)^2+(p.1:ℂ)*p.2+(p.2:ℂ)^2))) := by
  have hg := intGaussian_summable (div_pos (mul_pos Real.pi_pos hc) (by norm_num : (0:ℝ)<2))
  apply Summable.of_norm
  refine (hg.mul_of_nonneg hg (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  rintro ⟨m,n⟩
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.add_im,
    pow_two, Complex.mul_re, Complex.mul_im, mul_zero, zero_mul, sub_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left (real_Q_ge (m:ℝ) (n:ℝ)) (mul_pos Real.pi_pos hc).le]

private theorem inv_re_pos {c : ℂ} (hc : 0 < c.re) : 0 < (c⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos hc (Complex.normSq_pos.mpr (by intro h; simp [h] at hc))

private def theta (c : ℂ) : ℂ := ∑' p : ℤ × ℤ,
  Complex.exp (-Real.pi*c*((p.1:ℂ)^2+(p.1:ℂ)*p.2+(p.2:ℂ)^2))

private theorem middle_summable {c : ℂ} (hc : 0 < c.re) :
    Summable (fun p : ℤ × ℤ => Complex.exp
      (-3*Real.pi*c*(p.2:ℂ)^2/4 + Real.pi*Complex.I*p.1*p.2 - Real.pi/c*(p.1:ℂ)^2)) := by
  have ha := intGaussian_summable (mul_pos Real.pi_pos (inv_re_pos hc))
  have hb := intGaussian_summable (show 0 < 3*Real.pi*c.re/4 by positivity)
  apply Summable.of_norm
  refine (ha.mul_of_nonneg hb (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  rintro ⟨j,n⟩
  rw [Complex.norm_exp, ← Real.exp_add]
  apply le_of_eq
  congr 1
  simp only [div_eq_mul_inv, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im,
    Complex.inv_re, Complex.inv_im]
  norm_num
  ring

private theorem first_step {c : ℂ} (hc : 0 < c.re) (n : ℤ) :
    (∑' m : ℤ, Complex.exp (-Real.pi*c*((m:ℂ)^2+(m:ℂ)*n+(n:ℂ)^2))) =
      1 / c^(1/2:ℂ) * ∑' j : ℤ, Complex.exp
        (-3*Real.pi*c*(n:ℂ)^2/4 + Real.pi*Complex.I*j*n - Real.pi/c*(j:ℂ)^2) := by
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have h := Complex.tsum_exp_neg_quadratic hc (-c*n/2)
  have hsplit (m : ℤ) :
      Complex.exp (-Real.pi*c*((m:ℂ)^2+(m:ℂ)*n+(n:ℂ)^2)) =
        Complex.exp (-Real.pi*c*(n:ℂ)^2) *
        Complex.exp (-Real.pi*c*(m:ℂ)^2+2*Real.pi*(-c*n/2)*m) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp_rw [hsplit]
  rw [tsum_mul_left, h, ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc,
    ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  rw [← Complex.exp_add]
  congr 1
  field_simp [hc0]
  ring_nf
  norm_num [show Complex.I^4 = 1 by norm_num [pow_succ, Complex.I_sq], Complex.I_sq]
  ring

private theorem second_step {c : ℂ} (hc : 0 < c.re) (j : ℤ) :
    (∑' n : ℤ, Complex.exp
      (-3*Real.pi*c*(n:ℂ)^2/4 + Real.pi*Complex.I*j*n - Real.pi/c*(j:ℂ)^2)) =
      1 / (3*c/4)^(1/2:ℂ) * ∑' k : ℤ,
        Complex.exp (-Real.pi*(4/(3*c))*((j:ℂ)^2-(j:ℂ)*k+(k:ℂ)^2)) := by
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have hpos : 0 < (3*c/4).re := by simp; linarith
  have h := Complex.tsum_exp_neg_quadratic hpos (Complex.I*j/2)
  have hsplit (n : ℤ) : Complex.exp
      (-3*Real.pi*c*(n:ℂ)^2/4 + Real.pi*Complex.I*j*n - Real.pi/c*(j:ℂ)^2) =
      Complex.exp (-Real.pi/c*(j:ℂ)^2) *
      Complex.exp (-Real.pi*(3*c/4)*(n:ℂ)^2+2*Real.pi*(Complex.I*j/2)*n) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp_rw [hsplit]
  rw [tsum_mul_left, h, ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc,
    ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [← Complex.exp_add]
  congr 1
  field_simp [hc0]
  ring_nf
  norm_num [show Complex.I^4 = 1 by norm_num [pow_succ, Complex.I_sq], Complex.I_sq]
  ring

private theorem dual_re_pos {c : ℂ} (hc : 0 < c.re) : 0 < (4/(3*c)).re := by
  have : (4/(3*c):ℂ) = (4/3:ℝ) * c⁻¹ := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  exact mul_pos (by norm_num) (inv_re_pos hc)

private theorem theta_raw {c : ℂ} (hc : 0 < c.re) :
    theta c = (1/c^(1/2:ℂ)) * (1/(3*c/4)^(1/2:ℂ)) * theta (4/(3*c)) := by
  have hstart : theta c = ∑' n : ℤ, ∑' m : ℤ,
      Complex.exp (-Real.pi*c*((m:ℂ)^2+(m:ℂ)*n+(n:ℂ)^2)) := by
    rw [theta, (triangular_summable hc).tsum_prod]
    apply tsum_congr; intro n
    apply tsum_congr; intro m
    congr 1; ring
  rw [hstart]
  simp_rw [first_step hc]
  rw [tsum_mul_left, (middle_summable hc).tsum_comm]
  simp_rw [second_step hc]
  rw [tsum_mul_left, ← mul_assoc]
  congr 1
  rw [theta, (triangular_summable (dual_re_pos hc)).tsum_prod]
  calc
    _ = (∑' j : ℤ, ∑' k : ℤ, Complex.exp
        (-Real.pi*(4/(3*c))*(((-j:ℤ):ℂ)^2+((-j:ℤ):ℂ)*k+(k:ℂ)^2))) := by
      apply tsum_congr; intro j
      apply tsum_congr; intro k
      congr 1; push_cast; ring
    _ = _ := by
      simpa only using! (Equiv.neg ℤ).tsum_eq (fun j => ∑' k : ℤ, Complex.exp
        (-Real.pi*(4/(3*c))*((j:ℂ)^2+(j:ℂ)*k+(k:ℂ)^2)))

private theorem cpow_scale {c : ℂ} (hc0 : c ≠ 0) :
    (3*c/4)^(1/2:ℂ) = ((Real.sqrt 3 / 2 : ℝ):ℂ) * c^(1/2:ℂ) := by
  have hscale : (3*c/4:ℂ) = ((3/4:ℝ):ℂ)*c := by push_cast; ring
  rw [hscale, Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hc0),
    Complex.log_ofReal_mul (by norm_num) hc0, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hc0]
  congr 1
  have hpow : ((3/4:ℝ):ℂ)^(1/2:ℂ) = ((Real.sqrt 3/2:ℝ):ℂ) := by
    calc
      _ = Complex.ofReal ((3/4:ℝ)^(1/2:ℝ)) := by
        convert (Complex.ofReal_cpow (by norm_num : (0:ℝ) ≤ 3/4) (1/2)).symm using 1; push_cast; rfl
      _ = _ := by
        congr 1
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
        rw [show Real.sqrt (4 : ℝ) = 2 from
          (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  rw [Complex.cpow_def_of_ne_zero (by norm_num), ← Complex.ofReal_log (by norm_num)] at hpow
  exact hpow

private theorem theta_transform {c : ℂ} (hc : 0 < c.re) :
    theta c = 2/((Real.sqrt 3:ℂ)*c) * theta (4/(3*c)) := by
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  rw [theta_raw hc]
  congr 1
  rw [div_mul_div_comm, one_mul, cpow_scale hc0]
  have h : c^(1/2:ℂ) * (((Real.sqrt 3/2:ℝ):ℂ) * c^(1/2:ℂ)) =
      ((Real.sqrt 3/2:ℝ):ℂ)*c := by
    rw [mul_left_comm, ← Complex.cpow_add _ _ hc0]
    norm_num
  rw [h]
  push_cast
  ring

/- The upstream positive-definiteness and general Epstein summability proofs are private.
We need both for arbitrary integer exponents. -/
private theorem quad_pos (p : A2Index) : 0 < (a2QuadForm p.1.1 p.1.2 : ℝ) := by
  exact_mod_cast lt_of_le_of_ne (a2QuadForm_nonneg _ _) (fun h =>
    p.2 (Prod.ext ((a2QuadForm_eq_zero_iff _ _).mp h.symm).1
      ((a2QuadForm_eq_zero_iff _ _).mp h.symm).2))

private theorem epstein_summable (s : ℕ) (hs : 1 < s) :
    Summable (fun p : A2Index => ((a2QuadForm p.1.1 p.1.2 : ℝ))⁻¹ ^ s) := by
  let v (p : A2Index) : Fin 2 → ℤ := ![p.1.1, p.1.2]
  have hv : Function.Injective v := by
    intro p q h
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  have hk : (2 : ℝ) < (2 * s : ℕ) := by exact_mod_cast (by omega : 2 < 2 * s)
  have H := ((EisensteinSeries.summable_one_div_norm_rpow hk).comp_injective hv).mul_left (2^s : ℝ)
  apply H.of_nonneg_of_le (fun p => pow_nonneg (inv_nonneg.mpr (quad_pos p).le) _)
  intro p
  have hm : ‖v p‖ ^ 2 ≤ (p.1.1 : ℝ)^2 + (p.1.2 : ℝ)^2 := by
    simp only [v, EisensteinSeries.norm_eq_max_natAbs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    rcases le_total |(p.1.1 : ℝ)| |(p.1.2 : ℝ)| with h | h
    · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg (p.1.1 : ℝ)]
    · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg (p.1.2 : ℝ)]
  have hp : 0 < ‖v p‖ := norm_pos_iff.mpr fun h =>
    p.2 (Prod.ext (congrFun h 0) (congrFun h 1))
  change _ ≤ 2 ^ s * ‖v p‖ ^ (-((2 * s : ℕ) : ℝ))
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, pow_mul, ← inv_pow, ← mul_pow]
  apply pow_le_pow_left₀ (inv_nonneg.mpr (quad_pos p).le)
  rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hp), inv_mul_eq_div,
    div_le_iff₀ (quad_pos p)]
  linarith [a2QuadForm_ge_half_sum_sq p.1.1 p.1.2]

/-! The triangular theta series and the unit-covolume lattice. -/

def a2Theta (c : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, Complex.exp (-Real.pi * c * (a2QuadForm p.1 p.2 : ℂ))

theorem a2Theta_summable {c : ℂ} (hc : 0 < c.re) :
    Summable (fun p : ℤ × ℤ => Complex.exp (-Real.pi * c * (a2QuadForm p.1 p.2 : ℂ))) := by
  simpa [a2QuadForm] using triangular_summable hc

theorem a2Theta_transform {c : ℂ} (hc : 0 < c.re) :
    a2Theta c = 2 / ((Real.sqrt 3 : ℂ) * c) * a2Theta (4 / (3 * c)) := by
  simpa [a2Theta, theta, a2QuadForm] using theta_transform hc

def bGeom : ℝ := Real.sqrt 3 / 2
def tStar : ℝ := 2 / Real.sqrt 3
def cScale : ℝ := Real.pi * tStar

theorem bGeom_pos : 0 < bGeom := by unfold bGeom; positivity
theorem tStar_pos : 0 < tStar := by unfold tStar; positivity
theorem cScale_pos : 0 < cScale := mul_pos Real.pi_pos tStar_pos
theorem bGeom_sq : bGeom ^ 2 = 3 / 4 := by
  rw [bGeom, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem tStar_sq : tStar ^ 2 = 4 / 3 := by
  rw [tStar, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem cScale_eq : cScale = Real.pi / bGeom := by
  unfold cScale tStar bGeom
  ring

def unitA2Vec (p : ℤ × ℤ) : Point2 := (Real.sqrt bGeom)⁻¹ • a2Vec p.1 p.2

theorem norm_unitA2Vec_sq (p : ℤ × ℤ) :
    ‖unitA2Vec p‖ ^ 2 = (a2QuadForm p.1 p.2 : ℝ) / bGeom := by
  rw [unitA2Vec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt bGeom_pos.le, a2Vec_norm_sq, inv_mul_eq_div]

theorem shellParameter_unitA2Vec (p : ℤ × ℤ) :
    shellParameter (unitA2Vec p) = (a2QuadForm p.1 p.2 : ℝ) := by
  change bGeom * _ = _
  rw [norm_unitA2Vec_sq, mul_div_cancel₀ _ bGeom_pos.ne']

theorem rescaled_unitA2Vec_norm (a : ℝ) (ha : 0 < a) (p : ℤ × ℤ) :
    (Real.sqrt bGeom * a) * ‖unitA2Vec p‖ = a * ‖a2Vec p.1 p.2‖ := by
  have hb := Real.sqrt_pos.mpr bGeom_pos
  rw [unitA2Vec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
  field_simp [ha.ne']

theorem shellParameter_inv_scale (a : ℝ) (ha : 0 < a) (x : Point2) :
    shellParameter ((Real.sqrt bGeom * a)⁻¹ • x) = ‖x‖ ^ 2 / a ^ 2 := by
  change bGeom * ‖_‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, mul_pow, Real.sq_sqrt bGeom_pos.le]
  field_simp [bGeom_pos.ne', ha.ne']

def a2ThetaReal (t : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-Real.pi * t * (a2QuadForm p.1 p.2 : ℝ))

theorem a2Theta_real_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℤ × ℤ => Real.exp (-Real.pi * t * (a2QuadForm p.1 p.2 : ℝ))) := by
  simpa [Complex.norm_exp] using (a2Theta_summable (c := t) ht).norm

private theorem coe_a2ThetaReal (t : ℝ) : (a2ThetaReal t : ℂ) = a2Theta t := by
  simp [a2ThetaReal, a2Theta, Complex.ofReal_tsum]

theorem a2Theta_real_transform {t : ℝ} (ht : 0 < t) :
    a2ThetaReal t = tStar / t * a2ThetaReal (tStar ^ 2 / t) := by
  apply Complex.ofReal_injective
  rw [tStar_sq, div_div, Complex.ofReal_mul, coe_a2ThetaReal, coe_a2ThetaReal,
    a2Theta_transform (c := t) ht]
  unfold tStar
  push_cast
  ring_nf

theorem scaled_complex_gaussian_poisson {z : ℂ} (hz : 0 < z.re) {l : ℝ} (hl : 0 < l) :
    (∑' p : ℤ × ℤ, Complex.exp (-Real.pi * z * (l : ℂ) ^ 2 *
      (shellParameter (unitA2Vec p) : ℂ))) =
    ((bGeom : ℂ) * z * (l : ℂ) ^ 2)⁻¹ * ∑' p : ℤ × ℤ,
      Complex.exp (-Real.pi * ((bGeom : ℂ) ^ 2 * z * (l : ℂ) ^ 2)⁻¹ *
        (shellParameter (unitA2Vec p) : ℂ)) := by
  have hc : 0 < (z * (l : ℂ) ^ 2).re := by
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
    positivity
  have h1 : ((bGeom : ℂ) * z * (l : ℂ) ^ 2)⁻¹ =
      2 / ((Real.sqrt 3 : ℂ) * (z * (l : ℂ) ^ 2)) := by
    unfold bGeom
    push_cast
    ring
  have h2 : ((bGeom : ℂ) ^ 2 * z * (l : ℂ) ^ 2)⁻¹ = 4 / (3 * (z * (l : ℂ) ^ 2)) := by
    rw [← Complex.ofReal_pow, bGeom_sq]
    push_cast
    ring
  simp only [shellParameter_unitA2Vec, Complex.ofReal_intCast, h1, h2,
    mul_assoc (-(Real.pi : ℂ)) z ((l : ℂ)^2)]
  exact a2Theta_transform hc

private theorem shell_norm_scale (l : ℝ) (p : ℤ × ℤ) :
    (‖l • unitA2Vec p‖ : ℂ) ^ 2 =
      (l : ℂ) ^ 2 * (shellParameter (unitA2Vec p) : ℂ) / bGeom := by
  rw [← Complex.ofReal_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_unitA2Vec_sq, shellParameter_unitA2Vec]
  push_cast
  ring

theorem scaled_complex_gaussian_poisson_norm {z : ℂ} (hz : 0 < z.re) {l : ℝ} (hl : 0 < l) :
    (∑' p : ℤ × ℤ, Complex.exp (-Real.pi * z * (‖l • unitA2Vec p‖ : ℂ) ^ 2)) =
      (z * (l : ℂ) ^ 2)⁻¹ * ∑' p : ℤ × ℤ,
        Complex.exp (-Real.pi * z⁻¹ * (‖l⁻¹ • unitA2Vec p‖ : ℂ) ^ 2) := by
  have hb := bGeom_pos
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  have hz' : 0 < (z / bGeom).re := by rw [Complex.div_ofReal_re]; positivity
  have h := scaled_complex_gaussian_poisson hz' hl
  simp_rw [shell_norm_scale]
  convert h using 1
  · apply tsum_congr
    intro p
    congr 1
    ring
  · rw [mul_div_cancel₀ _ hb', show (bGeom : ℂ)^2 * (z / bGeom) = bGeom * z by
      field_simp]
    refine congrArg (fun w : ℂ => (z * (l : ℂ)^2)⁻¹ * w) ?_
    apply tsum_congr
    intro p
    congr 1
    rw [Complex.ofReal_inv]
    ring

theorem scaled_real_gaussian_poisson {t l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    (∑' p : ℤ × ℤ, Real.exp (-Real.pi * t * ‖l • unitA2Vec p‖ ^ 2)) =
      (t * l ^ 2)⁻¹ * ∑' p : ℤ × ℤ,
        Real.exp (-Real.pi * t⁻¹ * ‖l⁻¹ • unitA2Vec p‖ ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_tsum,
    Complex.ofReal_exp, Complex.ofReal_neg]
  exact scaled_complex_gaussian_poisson_norm (z := t) ht hl

theorem scaled_real_gaussian_summable {t l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    Summable (fun p : ℤ × ℤ => Real.exp (-Real.pi * t * ‖l • unitA2Vec p‖ ^ 2)) := by
  have hb := bGeom_pos
  refine (a2Theta_real_summable (t := t * l ^ 2 / bGeom) (by positivity)).congr ?_
  intro p
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_unitA2Vec_sq]
  congr 1
  ring

/-! Domination at zero via the dual heat sum on the interval [1, ∞). -/

private def latticeHeat (l t : ℝ) (p : ℤ × ℤ) :=
  Real.exp (-Real.pi * t * ‖l • unitA2Vec p‖ ^ 2)

private def heatSum (l t : ℝ) := ∑' p, latticeHeat l t p

private theorem heatSum_nonneg (l t : ℝ) : 0 ≤ heatSum l t :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

private theorem heatSum_le {l t : ℝ} (hl : 0 < l) (ht : 1 ≤ t) :
    heatSum l t ≤ heatSum l 1 := by
  refine Summable.tsum_le_tsum ?_ (scaled_real_gaussian_summable (zero_lt_one.trans_le ht) hl)
    (scaled_real_gaussian_summable zero_lt_one hl)
  intro p
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _)

private theorem abs_weight_integrable (A B : ℝ) :
    IntegrableOn (fun t => |wTilde A B t / t|) (Ioc (0 : ℝ) 1) := by
  apply ((show Continuous (fun t : ℝ => |A * t ^ 4 - B * t|) by fun_prop
    ).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self |>.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  unfold wTilde
  congr 1
  field_simp [ht.1.ne']

private theorem short_abs_integrable (A B : ℝ) {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun t => |wTilde A B t / t| * heatSum l t⁻¹) (Ioc (0 : ℝ) 1) := by
  refine ((abs_weight_integrable A B).mul_const (heatSum l 1)).mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ => heatSum l t⁻¹) :=
      Measurable.tsum (f := fun p t => latticeHeat l t⁻¹ p) (by intro p; unfold latticeHeat; fun_prop)
    exact (abs_weight_integrable A B).1.mul hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (heatSum_nonneg _ _))]
    exact mul_le_mul_of_nonneg_left (heatSum_le hl ((one_le_inv₀ ht.1).mpr ht.2)) (abs_nonneg _)

theorem weighted_theta_integrable (A B : ℝ) {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun t => |wTilde A B t| * ∑' p : ℤ × ℤ,
      Real.exp (-Real.pi * t * ‖l • unitA2Vec p‖ ^ 2)) (Ioc (0 : ℝ) 1) := by
  apply ((short_abs_integrable A B (inv_pos.mpr hl)).const_mul (l⁻¹ ^ 2)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [scaled_real_gaussian_poisson ht.1 hl, abs_div, abs_of_pos ht.1]
  unfold heatSum latticeHeat
  ring

private theorem hasSum_weighted_heat (w g : ℝ → ℝ) (hw : Measurable w) (hg : Measurable g)
    (hgpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t) {l : ℝ} (hl : 0 < l)
    (hi : IntegrableOn (fun t => |w t| * heatSum l (g t)) (Ioc (0 : ℝ) 1)) :
    HasSum (fun p => ∫ t in Ioo (0 : ℝ) 1, w t * latticeHeat l (g t) p)
      (∫ t in Ioo (0 : ℝ) 1, w t * heatSum l (g t)) := by
  refine hasSum_integral_of_dominated_convergence
    (fun p t => |w t| * latticeHeat l (g t) p) ?_ ?_ ?_ ?_ ?_
  · intro p
    unfold latticeHeat
    fun_prop
  · intro p
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < latticeHeat l (g t) p from Real.exp_pos _)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (scaled_real_gaussian_summable (hgpos t ht) hl).mul_left _
  · simp_rw [tsum_mul_left]
    exact hi.mono_set Ioo_subset_Ioc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (scaled_real_gaussian_summable (hgpos t ht) hl).hasSum.mul_left _

private theorem V_long_hasSum (A B : ℝ) {l : ℝ} (hl : 0 < l) :
    HasSum (fun p => V_long A B (l • unitA2Vec p))
      (∫ t in Ioo (0 : ℝ) 1, wTilde A B t * heatSum l t) :=
  hasSum_weighted_heat (wTilde A B) id (by unfold wTilde; fun_prop)
    measurable_id (fun _ ht => ht.1) hl (weighted_theta_integrable A B hl)

private theorem W_short_hasSum (A B : ℝ) {l : ℝ} (hl : 0 < l) :
    HasSum (fun p => W_short A B (l • unitA2Vec p))
      (∫ t in Ioo (0 : ℝ) 1, wTilde A B t / t * heatSum l t⁻¹) := by
  refine (hasSum_weighted_heat (fun t => wTilde A B t / t) (fun t => t⁻¹)
    (by unfold wTilde; fun_prop) (by fun_prop) (fun _ ht => inv_pos.mpr ht.1)
    hl (short_abs_integrable A B hl)).congr_fun ?_
  intro p
  have hset : (fun α : ℝ => α⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (one_lt_inv₀ hu.1).mpr hu.2
    · intro ht
      exact ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩
  rw [W_short, ← hset, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun α hα => (hasDerivAt_inv hα.1.ne').hasDerivWithinAt) inv_injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro α hα
  simp only [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg α)),
    inv_inv, latticeHeat]
  field_simp [hα.1.ne']

theorem V_long_lattice_summable (Cpos Cneg l : ℝ) (hl : 0 < l) :
    Summable (fun p => V_long Cpos Cneg (l • unitA2Vec p)) :=
  (V_long_hasSum Cpos Cneg hl).summable

theorem W_short_lattice_summable (Cpos Cneg l : ℝ) (hl : 0 < l) :
    Summable (fun p => W_short Cpos Cneg (l • unitA2Vec p)) :=
  (W_short_hasSum Cpos Cneg hl).summable

theorem V_long_W_short_scaled_poisson (Cpos Cneg l : ℝ) (hl : 0 < l) :
    (∑' p, V_long Cpos Cneg (l • unitA2Vec p)) =
      l⁻¹ ^ 2 * ∑' p, W_short Cpos Cneg (l⁻¹ • unitA2Vec p) := by
  rw [(V_long_hasSum _ _ hl).tsum_eq, (W_short_hasSum _ _ (inv_pos.mpr hl)).tsum_eq,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  unfold heatSum latticeHeat
  dsimp only
  rw [scaled_real_gaussian_poisson ht.1 hl]
  ring

private def moment (n : ℕ) (c x : ℝ) := x ^ n * Real.exp (-c * x)

private theorem moment_integrable (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (moment n c) (Ioi 0) := by
  change IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-c * x)) (Ioi 0)
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < (n : ℝ))
      zero_lt_one hc)

private theorem moment_integral (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), moment n c x = (n.factorial : ℝ) / c ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n : ℝ)) zero_lt_one
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < (n : ℝ)) hc
  simp only [div_one, mul_one] at h
  rw [Real.rpow_neg hc.le, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_succ, Real.rpow_natCast] at h
  simp only [Real.rpow_natCast, Real.rpow_one] at h
  exact h.trans (by rw [div_eq_mul_inv, mul_comm])

/-! Mellin moments above the self-dual splitting point. -/

def I1 (s : ℕ) (q : ℤ) : ℝ :=
  ∫ t in Ioi tStar, t ^ (s - 1) * Real.exp (-Real.pi * q * t)

def I2 (s : ℕ) (q : ℤ) : ℝ :=
  ∫ t in Ioi tStar, t ^ (-(s : ℤ)) * Real.exp (-Real.pi * q * t)

def ewaldTerm (s : ℕ) (q : ℤ) : ℝ := I1 s q + tStar ^ (2 * s - 1) * I2 s q

private theorem upper_moment (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi tStar, moment n a t) =
      (n.factorial : ℝ) * Real.exp (-a * tStar) / a ^ (n + 1) *
        ∑ j ∈ Finset.range (n + 1), (a * tStar) ^ j / (j.factorial : ℝ) := by
  induction n with
  | zero =>
    simpa [moment] using integral_exp_mul_Ioi (neg_neg_of_pos ha) tStar
  | succ n ih =>
    have hint (k : ℕ) := (moment_integrable k ha).mono_set (Ioi_subset_Ioi tStar_pos.le)
    have hderiv (t : ℝ) (_ht : t ∈ Ici tStar) :
        HasDerivAt (moment (n + 1) a)
          (((n : ℝ) + 1) * moment n a t - a * moment (n + 1) a t) t := by
      unfold moment
      convert (hasDerivAt_pow (n + 1) t).mul
        (((hasDerivAt_id' t).const_mul (-a)).exp) using 1
      push_cast
      ring
    have hlim : Tendsto (moment (n + 1) a) atTop (𝓝 0) := by
      unfold moment
      simpa only [Real.rpow_natCast] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n + 1 : ℕ) : ℝ) a ha
    have hi := (hint n).const_mul ((n : ℝ) + 1)
    have hj := (hint (n + 1)).const_mul a
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hi.sub hj) hlim
    rw [integral_sub hi hj, integral_const_mul, integral_const_mul, ih] at h
    rw [Finset.sum_range_succ _ (n + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ ha.ne'
    rw [show a * (∫ t in Ioi tStar, moment (n + 1) a t) =
      ((n : ℝ) + 1) * ((n.factorial : ℝ) * Real.exp (-a * tStar) / a ^ (n + 1) *
        ∑ j ∈ Finset.range (n + 1), (a * tStar) ^ j / (j.factorial : ℝ)) +
      moment (n + 1) a tStar by linarith]
    unfold moment
    rw [mul_pow]
    field_simp
    ring

theorem I1_eq (s : ℕ) (hs : 1 ≤ s) (q : ℤ) (hq : 0 < q) :
    I1 s q = ((s - 1).factorial : ℝ) * Real.exp (-cScale * q) / (Real.pi * q) ^ s *
      ∑ j ∈ Finset.range s, (cScale * q) ^ j / (j.factorial : ℝ) := by
  have h := upper_moment (s - 1) (a := Real.pi * q) (by positivity)
  rw [Nat.sub_add_cancel hs, neg_mul, show Real.pi * (q : ℝ) * tStar = cScale * q by
    unfold cScale; ring] at h
  simpa only [I1, moment, neg_mul] using h

private theorem change_upper_variable (f : ℝ → ℝ) :
    (∫ t in Ioi tStar, f t) = ∫ u in Ioi (0 : ℝ), tStar * f (tStar * (1 + u)) := by
  have ht := tStar_pos
  have he : (fun u : ℝ => tStar * (1 + u)) '' Ioi (0 : ℝ) = Ioi tStar := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact lt_mul_of_one_lt_right ht (lt_add_of_pos_right 1 hu)
    · intro hx
      refine ⟨x / tStar - 1, sub_pos.mpr ((one_lt_div ht).mpr hx), ?_⟩
      field_simp
      ring
  have hj : InjOn (fun u : ℝ => tStar * (1 + u)) (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => add_left_cancel (mul_left_cancel₀ ht.ne' h)
  have hd (u : ℝ) (_hu : u ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun v => tStar * (1 + v)) tStar (Ioi (0 : ℝ)) u := by
    simpa using (((hasDerivAt_id' u).const_add 1).const_mul tStar).hasDerivWithinAt
      (s := Ioi (0 : ℝ))
  rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hj]
  simp only [abs_of_pos ht, smul_eq_mul]

theorem I2_eq (s : ℕ) (q : ℤ) :
    I2 s q = tStar ^ (1 - (s : ℤ)) * Real.exp (-cScale * q) *
      ∫ u in Ioi (0 : ℝ), Real.exp (-(cScale * q) * u) / (1 + u) ^ s := by
  rw [I2, change_upper_variable, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  rw [show -Real.pi * q * (tStar * (1 + u)) =
    -cScale * q + -(cScale * q) * u by unfold cScale; ring, Real.exp_add,
    zpow_sub₀ tStar_pos.ne', zpow_one, zpow_neg, zpow_natCast, zpow_natCast, mul_pow]
  ring

def shellQ (p : A2Index) : ℤ := a2QuadForm p.1.1 p.1.2

theorem shellQ_pos (p : A2Index) : 0 < shellQ p := by
  unfold shellQ
  exact_mod_cast quad_pos p

/-! Mellin inversion with the origin removed. -/

private theorem theta_sub_one {t : ℝ} (ht : 0 < t) :
    (∑' p : A2Index, Real.exp (-Real.pi * shellQ p * t)) = a2ThetaReal t - 1 := by
  let f := fun p : ℤ × ℤ => Real.exp (-Real.pi * t * a2QuadForm p.1 p.2)
  have h : (∑' p : A2Index, f p) = a2ThetaReal t - 1 := by
    refine (tsum_subtype {p : ℤ × ℤ | p ≠ (0,0)} f).trans ?_
    have hf : Summable f := a2Theta_real_summable ht
    change _ = (∑' p, f p) - 1
    rw [hf.tsum_eq_add_tsum_ite (0,0), show f (0,0) = 1 by simp [f, a2QuadForm],
      add_sub_cancel_left]
    apply tsum_congr
    intro p
    by_cases h0 : p = (0,0) <;> simp [h0, Set.indicator, f, a2QuadForm]
  rw [← h]
  apply tsum_congr
  intro p
  unfold shellQ f
  congr 1
  ring

private theorem moment_zeta (n : ℕ) (p : A2Index) :
    (∫ t in Ioi (0 : ℝ), moment n (Real.pi * shellQ p) t) =
      ((n.factorial : ℝ) * Real.pi ^ (-((n+1 : ℕ) : ℤ))) * ((shellQ p : ℝ)⁻¹ ^ (n+1)) := by
  have hp := shellQ_pos p
  rw [moment_integral n (by positivity), zpow_neg, zpow_natCast, mul_pow]
  ring

private theorem weighted_integrals (n : ℕ) (hn : 1 < n + 1) (w : ℝ → ℝ) (hw : Measurable w)
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ t ∈ Ioi a, |w t| ≤ t ^ n) :
    HasSum (fun p : A2Index => ∫ t in Ioi a, w t * Real.exp (-Real.pi * shellQ p * t))
      (∫ t in Ioi a, w t * (a2ThetaReal t - 1)) := by
  let F := fun (p : A2Index) (t : ℝ) => w t * Real.exp (-Real.pi * shellQ p * t)
  let G := fun p => moment n (Real.pi * shellQ p)
  have hi (p) : IntegrableOn (G p) (Ioi 0) := by
    have hp := shellQ_pos p
    exact moment_integrable _ (by positivity)
  have hne (p) : ∀ᵐ t ∂volume.restrict (Ioi a), ‖F p t‖ ≤ G p t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [F, G, moment, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
    exact mul_le_mul_of_nonneg_right (hbound _ ht) (Real.exp_pos _).le
  have hF (p) : IntegrableOn (F p) (Ioi a) :=
    ((hi p).mono_set (Ioi_subset_Ioi ha)).mono' (by unfold F; fun_prop) (hne p)
  have hg : Summable (fun p => ∫ t in Ioi (0 : ℝ), G p t) := by
    simp_rw [G, moment_zeta]
    exact (epstein_summable _ hn).mul_left _
  have hs : Summable (fun p => ∫ t in Ioi a, ‖F p t‖) := by
    refine hg.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun p => ?_)
    refine (integral_mono_ae (hF p).norm ((hi p).mono_set (Ioi_subset_Ioi ha)) (hne p)).trans ?_
    refine setIntegral_mono_set (hi p) ?_ (Eventually.of_forall (Ioi_subset_Ioi ha))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  have he : (∫ t in Ioi a, ∑' p, F p t) = ∫ t in Ioi a, w t * (a2ThetaReal t - 1) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [F, tsum_mul_left, theta_sub_one (lt_of_le_of_lt ha ht)]
  rw [← he]
  exact hasSum_integral_of_summable_integral_norm (F := F) hF hs

private theorem theta_mellin (n : ℕ) (hn : 1 < n + 1) :
    (∫ t in Ioi (0 : ℝ), t ^ n * (a2ThetaReal t - 1)) =
      (n.factorial : ℝ) * Real.pi ^ (-((n + 1 : ℕ) : ℤ)) *
        ∑' p : A2Index, (shellQ p : ℝ)⁻¹ ^ (n + 1) := by
  have h := weighted_integrals n hn (fun t => t ^ n) (by fun_prop) le_rfl
    (fun t ht => (abs_of_nonneg (pow_nonneg (le_of_lt ht) n)).le)
  rw [← h.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro p
  simpa only [moment, neg_mul] using moment_zeta n p

private theorem theta_integrable (n : ℕ) (hn : 1 < n + 1) :
    IntegrableOn (fun t => t ^ n * (a2ThetaReal t - 1)) (Ioi (0 : ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [theta_mellin n hn]
  have hZ : 0 < ∑' p : A2Index, (shellQ p : ℝ)⁻¹ ^ (n + 1) :=
    (epstein_summable _ hn).tsum_pos (fun p => (pow_pos (inv_pos.mpr (quad_pos p)) _).le)
      ⟨(1, 0), by decide⟩ (by norm_num [a2QuadForm])
  positivity

private theorem theta_upper (n : ℕ) (hn : 1 < n + 1) :
    HasSum (fun p : A2Index => ewaldTerm (n + 1) (shellQ p))
      ((∫ t in Ioi tStar, t ^ n * (a2ThetaReal t - 1)) +
      tStar ^ (2 * (n + 1) - 1) *
      ∫ t in Ioi tStar, t ^ (-((n + 1 : ℕ) : ℤ)) * (a2ThetaReal t - 1)) := by
  have h1 := weighted_integrals n hn (fun t => t ^ n) (by fun_prop) tStar_pos.le
    (fun t ht => (abs_of_nonneg (pow_nonneg (tStar_pos.trans ht).le n)).le)
  have h2 := weighted_integrals n hn (fun t => t ^ (-((n + 1 : ℕ) : ℤ)))
    (by fun_prop) tStar_pos.le (by
      intro t ht
      have h : 1 ≤ tStar := by nlinarith [tStar_sq, tStar_pos]
      have ht' : 1 ≤ t := h.trans (le_of_lt ht)
      rw [zpow_neg, zpow_natCast, abs_of_nonneg (by have := zero_le_one.trans ht'; positivity)]
      exact (inv_le_one_of_one_le₀ (one_le_pow₀ ht')).trans (one_le_pow₀ ht'))
  exact h1.add (h2.mul_left _)

private theorem elementary_correction (n : ℕ) :
    (∫ t in Ioc (0 : ℝ) tStar, (tStar * t ^ n - t ^ (n + 1))) =
      tStar ^ (n + 2) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
  have hi (k : ℕ) : IntegrableOn (fun t : ℝ => t ^ k) (Ioc (0 : ℝ) tStar) :=
    ((continuous_id'.pow k).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [integral_sub ((hi n).const_mul _) (hi (n + 1)), integral_const_mul,
    ← intervalIntegral.integral_of_le tStar_pos.le,
    ← intervalIntegral.integral_of_le tStar_pos.le, integral_pow, integral_pow]
  rw [zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _), Nat.cast_succ,
    pow_succ tStar (n + 1)]
  field_simp
  ring

/-- Subtract the elementary correction before pulling the lower interval back
by the involution t ↦ tStar² / t. -/
private theorem invert_small_integral (n : ℕ) :
    (∫ t in Ioc (0 : ℝ) tStar,
      (t ^ (n + 1) * (a2ThetaReal t - 1) - (tStar * t ^ n - t ^ (n + 1)))) =
    tStar ^ (2 * (n + 2) - 1) *
      ∫ t in Ioi tStar, t ^ (-((n + 2 : ℕ) : ℤ)) * (a2ThetaReal t - 1) := by
  have hp := tStar_pos
  let g := fun t : ℝ => tStar ^ 2 * t⁻¹
  have he (t : ℝ) : g t = tStar ^ 2 / t := div_eq_mul_inv _ _ |>.symm
  have hset : g '' Ioi tStar = Ioo (0 : ℝ) tStar := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h := hp.trans ht
      rw [he t]
      exact ⟨by positivity, (div_lt_iff₀ h).mpr (by rw [sq]; exact mul_lt_mul_of_pos_left ht hp)⟩
    · rintro ⟨hx, hx'⟩
      refine ⟨tStar ^ 2 / x, (lt_div_iff₀ hx).mpr ((mul_lt_mul_of_pos_left hx' hp).trans_eq (sq tStar).symm), ?_⟩
      unfold g
      field_simp
  have hd (t : ℝ) (ht : t ∈ Ioi tStar) :
      HasDerivWithinAt g (tStar ^ 2 * (-(t ^ 2)⁻¹)) (Ioi tStar) t :=
    ((hasDerivAt_inv (hp.trans ht).ne').const_mul _).hasDerivWithinAt
  have hj : InjOn g (Ioi tStar) :=
    fun _ _ _ _ h => inv_injective (mul_left_cancel₀ (pow_ne_zero 2 hp.ne') h)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← hset,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hj, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' := hp.trans ht
  dsimp only
  rw [smul_eq_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)), he t,
    a2Theta_real_transform (by positivity : 0 < tStar ^ 2 / t),
    div_div_cancel₀ (by positivity : tStar ^ 2 ≠ 0), zpow_neg, zpow_natCast,
    show 2 * (n + 2) - 1 = 2 * n + 3 by omega, pow_add tStar (2 * n) 3, pow_mul,
    pow_succ _ n, div_pow, pow_add t n 2]
  field_simp
  ring

private theorem ewald_aux (n : ℕ) :
    (((n + 1).factorial : ℝ) * Real.pi ^ (-((n + 2 : ℕ) : ℤ))) *
      (∑' p : A2Index, (shellQ p : ℝ)⁻¹ ^ (n + 2)) =
    tStar ^ (n + 2) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) +
      ∑' p : A2Index, ewaldTerm (n + 2) (shellQ p) := by
  have hi := theta_integrable (n + 1) (by omega)
  have hlo := hi.mono_set (show Ioc (0 : ℝ) tStar ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hhi := hi.mono_set (Ioi_subset_Ioi tStar_pos.le)
  have hpoly : IntegrableOn (fun t => tStar * t ^ n - t ^ (n + 1)) (Ioc 0 tStar) :=
    ((show Continuous (fun t => tStar * t ^ n - t ^ (n + 1)) by fun_prop
      ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h := invert_small_integral n
  rw [integral_sub hlo hpoly, elementary_correction] at h
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hlo hhi
  rw [Ioc_union_Ioi_eq_Ioi tStar_pos.le, theta_mellin _ (by omega)] at hsplit
  rw [hsplit, (theta_upper (n + 1) (by omega)).tsum_eq]
  rw [← h]
  ring

theorem ewaldTerm_summable (s : ℕ) (hs : 2 ≤ s) :
    Summable (fun p : A2Index => ewaldTerm s (shellQ p)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact (theta_upper (n + 1) (by omega)).summable

theorem ewald_identity (s : ℕ) (hs : 2 ≤ s) :
    ((s - 1).factorial : ℝ) * Real.pi ^ (-(s : ℤ)) *
      (∑' p : A2Index, (shellQ p : ℝ)⁻¹ ^ s) =
    tStar ^ s / ((s : ℝ) * (s - 1 : ℝ)) +
      ∑' p : A2Index, ewaldTerm s (shellQ p) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [show ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 by push_cast; ring,
    show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; rfl]
  exact ewald_aux n

theorem Z_A2_6_ewald :
    2 * Real.pi ^ (-(3 : ℤ)) * Z_A2_6 = tStar ^ 3 / (3 * 2) +
      ∑' p : A2Index, (I1 3 (shellQ p) + tStar ^ 5 * I2 3 (shellQ p)) := by
  have h := ewald_identity 3 (by decide)
  norm_num [Nat.factorial, ewaldTerm, shellQ, Z_A2_6] at h ⊢
  exact h

theorem Z_A2_12_ewald :
    120 * Real.pi ^ (-(6 : ℤ)) * Z_A2_12 = tStar ^ 6 / (6 * 5) +
      ∑' p : A2Index, (I1 6 (shellQ p) + tStar ^ 11 * I2 6 (shellQ p)) := by
  have h := ewald_identity 6 (by decide)
  norm_num [Nat.factorial, ewaldTerm, shellQ, Z_A2_12] at h ⊢
  exact h

/-! Enumeration up to the last retained shell. -/

def ewaldShells : List (ℤ × ℕ) :=
  [(1,6), (3,6), (4,6), (7,12), (9,6), (12,6), (13,12), (16,6), (19,12), (21,12), (25,6)]

def smallPoints : Finset A2Index :=
  ((Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5).subtype
    (fun p => p ≠ (0,0))).filter (fun p => shellQ p ≤ 25)

private theorem coords_le_five (m n : ℤ) (h : a2QuadForm m n ≤ 25) :
    -5 ≤ m ∧ m ≤ 5 := by
  have hq : 3 * m ^ 2 ≤ 4 * a2QuadForm m n := by
    unfold a2QuadForm
    nlinarith [sq_nonneg (m + 2 * n)]
  constructor
  · by_contra! hm
    have : m ≤ -6 := by omega
    nlinarith
  · by_contra! hm
    have : 6 ≤ m := by omega
    nlinarith

theorem mem_smallPoints (p : A2Index) : p ∈ smallPoints ↔ shellQ p ≤ 25 := by
  simp only [smallPoints, Finset.mem_filter, Finset.mem_subtype, Finset.mem_product, Finset.mem_Icc]
  refine and_iff_right_of_imp ?_
  intro h
  refine ⟨coords_le_five _ _ h, coords_le_five p.1.2 p.1.1 ?_⟩
  rw [show a2QuadForm p.1.2 p.1.1 = shellQ p by unfold shellQ a2QuadForm; ring]
  exact h

theorem shellQ_ge_27 {p : A2Index} (hp : 25 < shellQ p) : 27 ≤ shellQ p := by
  have hm : shellQ p % 36 ∈ mod36Residues := a2QuadForm_mod_36 _ _
  by_contra! h
  rw [show shellQ p = 26 by omega] at hm
  exact (by decide : (26 : ℤ) % 36 ∉ mod36Residues) hm

theorem smallPoints_card : smallPoints.card = 90 := by decide +kernel

theorem ewaldShells_exact :
    (ewaldShells.map Prod.fst).Nodup ∧
    (∀ p ∈ smallPoints, shellQ p ∈ ewaldShells.map Prod.fst) ∧
    (∀ z ∈ ewaldShells, (smallPoints.filter (fun p => shellQ p = z.1)).card = z.2) := by
  decide +kernel

theorem sum_smallPoints (f : ℤ → ℝ) :
    ∑ p ∈ smallPoints, f (shellQ p) =
      (ewaldShells.map fun z => (z.2 : ℝ) * f z.1).sum := by
  obtain ⟨hn, hmem, hcard⟩ := ewaldShells_exact
  rw [← Finset.sum_fiberwise_of_maps_to (g := shellQ) (t := (ewaldShells.map Prod.fst).toFinset)
    (fun p hp => List.mem_toFinset.mpr (hmem _ hp)) (fun p => f (shellQ p)),
    List.sum_toFinset _ hn, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  dsimp only [Function.comp_apply]
  rw [← hcard z hz]
  conv_rhs => rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun p hp => congrArg f (Finset.mem_filter.mp hp).2

/-! Normalized moments, in the variables used by the scaled exponential integral. -/

def normalizedEwaldTerm (s : ℕ) (q : ℤ) : ℝ :=
  Real.pi ^ s / ((s - 1).factorial : ℝ) * ewaldTerm s q

private theorem dual_moment_scale (s : ℕ) (hs : 1 ≤ s) (q : ℤ) :
    tStar ^ (2 * s - 1) * I2 s q =
      tStar ^ s * Real.exp (-(cScale * q)) *
      ∫ u in Ioi (0 : ℝ), Real.exp (-(cScale * q) * u) / (1 + u) ^ s := by
  have h : tStar ^ (2 * s - 1) * tStar ^ (1 - (s : ℤ)) = tStar ^ s := by
    rw [← zpow_natCast, ← zpow_add₀ tStar_pos.ne',
      show ((2 * s - 1 : ℕ) : ℤ) + (1 - (s : ℤ)) = (s : ℤ) by omega, zpow_natCast]
  rw [I2_eq, ← mul_assoc, ← mul_assoc, h, neg_mul]

theorem normalizedEwaldTerm_eq (s : ℕ) (hs : 1 ≤ s) (q : ℤ) (hq : 0 < q) :
    normalizedEwaldTerm s q = Real.exp (-(cScale * q)) *
      ((∑ j ∈ Finset.range s, (cScale * q) ^ j / (j.factorial : ℝ)) / (q : ℝ) ^ s +
        cScale ^ s / ((s - 1).factorial : ℝ) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-(cScale * q) * u) / (1 + u) ^ s) := by
  rw [normalizedEwaldTerm, ewaldTerm, I1_eq s hs q hq, dual_moment_scale s hs, neg_mul]
  unfold cScale
  rw [mul_pow, mul_pow]
  field_simp

private theorem primal_moment_scale (s : ℕ) (hs : 1 ≤ s) (q : ℤ) :
    I1 s q = tStar ^ s * Real.exp (-(cScale * q)) *
      ∫ u in Ioi (0 : ℝ), (1 + u) ^ (s - 1) * Real.exp (-(cScale * q) * u) := by
  rw [I1, change_upper_variable, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  rw [show -Real.pi * q * (tStar * (1 + u)) =
    -(cScale * q) + -(cScale * q) * u by unfold cScale; ring, Real.exp_add,
    mul_pow, show tStar ^ s = tStar * tStar ^ (s - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hs]]
  ring

private theorem exp_integral_bound (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (h : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ f u ∧ f u ≤ Real.exp (-a * u)) :
    (∫ u in Ioi (0 : ℝ), f u) ≤ 1 / a := by
  have hn := neg_neg_of_pos ha
  refine (integral_mono_of_nonneg ?_ (integrableOn_exp_mul_Ioi hn 0) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (h u hu).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (h u hu).2
  · rw [integral_exp_mul_Ioi hn]
    simp

theorem normalizedEwaldTerm_nonneg (s : ℕ) (q : ℤ) : 0 ≤ normalizedEwaldTerm s q := by
  have ht := tStar_pos
  have h1 : 0 ≤ I1 s q := setIntegral_nonneg measurableSet_Ioi fun t h => by
    have := ht.trans h
    positivity
  have h2 : 0 ≤ I2 s q := setIntegral_nonneg measurableSet_Ioi fun t h => by
    have := ht.trans h
    positivity
  unfold normalizedEwaldTerm ewaldTerm
  positivity

theorem normalizedEwaldTerm_le (s : ℕ) (hs : 1 ≤ s) (q : ℤ)
    (h : ((s - 1 : ℕ) : ℝ) < cScale * q) :
    normalizedEwaldTerm s q ≤ cScale ^ s / ((s - 1).factorial : ℝ) * Real.exp (-(cScale * q)) *
      (1 / (cScale * q - ((s - 1 : ℕ) : ℝ)) + 1 / (cScale * q)) := by
  have hx := (Nat.cast_nonneg (α := ℝ) (s - 1)).trans_lt h
  have ht := tStar_pos
  rw [normalizedEwaldTerm, ewaldTerm, primal_moment_scale s hs, dual_moment_scale s hs,
    ← mul_add, ← mul_assoc, show Real.pi ^ s / ((s - 1).factorial : ℝ) *
      (tStar ^ s * Real.exp (-(cScale * q))) =
      cScale ^ s / ((s - 1).factorial : ℝ) * Real.exp (-(cScale * q)) by
        unfold cScale; rw [mul_pow]; ring]
  apply mul_le_mul_of_nonneg_left _ (by have := cScale_pos; positivity)
  apply add_le_add
  · apply exp_integral_bound _ (sub_pos.mpr h)
    intro u hu
    have hu' : 0 < u := hu
    refine ⟨by positivity, ?_⟩
    rw [show -(cScale * q - ((s - 1 : ℕ) : ℝ)) * u =
      ((s - 1 : ℕ) : ℝ) * u + -(cScale * q) * u by ring, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by simpa [add_comm] using Real.add_one_le_exp u) _) (Real.exp_pos _).le
  · apply exp_integral_bound _ hx
    intro u hu
    have hu' : 0 < u := hu
    exact ⟨by positivity, div_le_self (Real.exp_pos _).le (one_le_pow₀ (by linarith))⟩

private theorem cScale_bounds : 18 / 5 < cScale ∧ cScale < 4 := by
  have h1 : 23 / 20 < tStar := by nlinarith [tStar_sq, tStar_pos]
  have h2 : tStar < 6 / 5 := by nlinarith [tStar_sq, tStar_pos]
  unfold cScale
  constructor
  · nlinarith [Real.pi_gt_d2]
  · nlinarith [Real.pi_lt_d2, Real.pi_pos]

private theorem exp_cScale_ge : 36 ≤ Real.exp cScale := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 18 / 5) 10
  refine le_trans ?_ (h.trans (Real.exp_le_exp.mpr cScale_bounds.1.le))
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem exp_shell_le (n : ℕ) :
    Real.exp (-(cScale * ((n : ℝ) + 27))) ≤ (1 / 36 : ℝ) ^ 27 * (1 / 36 : ℝ) ^ n := by
  rw [Real.exp_neg, mul_comm cScale, show (n : ℝ) + 27 = ((n + 27 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, ← inv_pow, mul_comm, ← pow_add]
  exact pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) exp_cScale_ge) _

/-! The sign of the completed square distinguishes the two possible second coordinates. -/

abbrev EwaldTailIndex := {p : A2Index // p ∉ smallPoints}

theorem mem_ewaldTail_iff (p : A2Index) : p ∉ smallPoints ↔ 27 ≤ shellQ p := by
  rw [mem_smallPoints]
  exact ⟨fun h => shellQ_ge_27 (lt_of_not_ge h), by omega⟩

private def tailOffset (p : EwaldTailIndex) := (shellQ p.1 - 27).toNat

private theorem offset_eq (p : EwaldTailIndex) :
    shellQ p.1 = (tailOffset p : ℤ) + 27 := by
  have h := (mem_ewaldTail_iff _).mp p.2
  unfold tailOffset
  omega

private theorem first_coord_bound (m n q : ℤ) (hq : 27 ≤ q) (he : a2QuadForm m n = q) :
    -(q / 3) ≤ m ∧ m ≤ q / 3 := by
  have h : m ^ 2 ≤ 2 * q := by
    have h' := a2QuadForm_ge_half_sum_sq m n
    rw [he] at h'
    exact_mod_cast (show (m : ℝ) ^ 2 ≤ 2 * (q : ℝ) by nlinarith [sq_nonneg (n : ℝ)])
  have hq' : 18 * q ≤ q ^ 2 := by nlinarith
  have h1 : -q ≤ 3 * m := by
    by_contra! ht
    nlinarith [mul_nonneg (show 0 ≤ -q - 3 * m by omega) (show 0 ≤ q - 3 * m by omega)]
  have h2 : 3 * m ≤ q := by
    by_contra! ht
    nlinarith [mul_nonneg (show 0 ≤ 3 * m - q by omega) (show 0 ≤ 3 * m + q by omega)]
  omega

theorem tail_shell_card_le (S : Finset EwaldTailIndex) (q : ℤ) (hq : 27 ≤ q)
    (hS : ∀ p ∈ S, shellQ p.1 = q) : S.card ≤ 2 * q.toNat := by
  let key (p : EwaldTailIndex) : ℤ × Bool :=
    (p.1.1.1, decide (0 ≤ p.1.1.1 + 2 * p.1.1.2))
  let T := Finset.Icc (-(q / 3)) (q / 3) ×ˢ (Finset.univ : Finset Bool)
  have hT : T.card ≤ 2 * q.toNat := by
    simp only [T, Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_bool]
    omega
  refine le_trans (Finset.card_le_card_of_injOn key ?_ ?_) hT
  · intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      (first_coord_bound _ _ q hq (hS _ hp)), Finset.mem_univ _⟩
  · rintro ⟨⟨⟨m,n⟩, hn⟩, hp⟩ hp' ⟨⟨⟨a,b⟩, hb⟩, hr⟩ hr' h
    have hqeq := (hS _ hp').trans (hS _ hr').symm
    change a2QuadForm m n = a2QuadForm a b at hqeq
    have hm : m = a := congrArg Prod.fst h
    subst a
    have hsign : (0 ≤ m + 2 * n) ↔ (0 ≤ m + 2 * b) := by
      simpa only [key, decide_eq_decide] using congrArg Prod.snd h
    have hsq : (m + 2 * n)^2 = (m + 2 * b)^2 := by
      unfold a2QuadForm at hqeq
      linarith
    have hn' : n = b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h' <;> omega
    subst b
    rfl

private theorem coefficient_le {s : ℕ} (hs : s = 3 ∨ s = 6) :
    cScale ^ s / ((s - 1).factorial : ℝ) ≤ 35 := by
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ cScale_pos.le cScale_bounds.2.le s)
    (by positivity : (0 : ℝ) ≤ (s - 1).factorial)).trans ?_
  rcases hs with rfl | rfl <;> norm_num [Nat.factorial]

private theorem tail_shell_le {s : ℕ} (hs : s = 3 ∨ s = 6) (n : ℕ) :
    2 * ((n : ℝ) + 27) * normalizedEwaldTerm s ((n : ℤ) + 27) ≤
      (140 / 3 * (1 / 36 : ℝ) ^ 27) * (1 / 36 : ℝ) ^ n := by
  let q : ℝ := n + 27
  have hq : 27 ≤ q := by unfold q; simp
  have hq' : 0 < q := by linarith
  have hs' : ((s - 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show s - 1 ≤ 5 by omega)
  have hd : 3 * q ≤ cScale * q - ((s - 1 : ℕ) : ℝ) := by nlinarith [cScale_bounds.1]
  have hd' : 3 * q ≤ cScale * q := by nlinarith [cScale_bounds.1]
  have hp : 0 < 3 * q := by positivity
  have hu := normalizedEwaldTerm_le s (by omega) ((n : ℤ) + 27)
  push_cast at hu
  have h := hu (by change _ < cScale * q; linarith)
  have hsum := add_le_add (one_div_le_one_div_of_le hp hd) (one_div_le_one_div_of_le hp hd')
  have hprod := mul_le_mul (coefficient_le hs) (exp_shell_le n) (Real.exp_pos _).le
    (by norm_num : (0 : ℝ) ≤ 35)
  have htot := h.trans (mul_le_mul hprod hsum
    (by have := hp.trans_le hd; have := hp.trans_le hd'; positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_left htot (show 0 ≤ 2 * q by positivity)).trans_eq ?_
  field_simp
  ring

def normalizedEwaldTail (s : ℕ) : ℝ :=
  ∑' p : EwaldTailIndex, normalizedEwaldTerm s (shellQ p.1)

private theorem finite_tail_le {s : ℕ} (hs : s = 3 ∨ s = 6) (S : Finset EwaldTailIndex) :
    (∑ p ∈ S, normalizedEwaldTerm s (shellQ p.1)) ≤
      (140 / 3 * (1 / 36 : ℝ) ^ 27) * (1 - 1 / 36)⁻¹ := by
  let r : ℝ := 1 / 36
  have hg := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ r)
    (by norm_num : r < 1)).mul_left (140 / 3 * r ^ 27)
  rw [← Finset.sum_fiberwise_of_maps_to (g := tailOffset) (t := S.image tailOffset)
    (fun p hp => Finset.mem_image_of_mem tailOffset hp)
    (fun p => normalizedEwaldTerm s (shellQ p.1))]
  refine le_trans (b := ∑ n ∈ S.image tailOffset, 140 / 3 * r ^ 27 * r ^ n) ?_ ?_
  · apply Finset.sum_le_sum
    intro n _
    let T := S.filter (fun p => tailOffset p = n)
    have hT (p) (hp : p ∈ T) : shellQ p.1 = (n : ℤ) + 27 := by
      rw [offset_eq, (Finset.mem_filter.mp hp).2]
    have hcount := tail_shell_card_le T ((n : ℤ) + 27) (by omega) hT
    have hc : (T.card : ℝ) ≤ 2 * ((n : ℝ) + 27) := by
      exact_mod_cast (show T.card ≤ 2 * (n + 27) by omega)
    calc
      _ = ∑ _p ∈ T, normalizedEwaldTerm s ((n : ℤ) + 27) :=
        Finset.sum_congr rfl fun p hp => congrArg _ (hT p hp)
      _ = (T.card : ℝ) * normalizedEwaldTerm s ((n : ℤ) + 27) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc (normalizedEwaldTerm_nonneg s _)).trans
        (tail_shell_le hs n)
  · rw [← hg.tsum_eq]
    exact hg.summable.sum_le_tsum _ (fun i _ => by unfold r; positivity)

theorem normalizedEwaldTail_bounds (s : ℕ) (hs : s = 3 ∨ s = 6) :
    0 ≤ normalizedEwaldTail s ∧ normalizedEwaldTail s < 91 / 10 ^ 42 := by
  constructor
  · exact tsum_nonneg fun _ => normalizedEwaldTerm_nonneg _ _
  · exact lt_of_le_of_lt
      (Real.tsum_le_of_sum_le (fun _ => normalizedEwaldTerm_nonneg s _) (finite_tail_le hs))
      (by norm_num)

theorem Z_A2_6_tail_bound :
    0 ≤ normalizedEwaldTail 3 ∧ normalizedEwaldTail 3 ≤ 4 / 10 ^ 40 :=
  ⟨(normalizedEwaldTail_bounds 3 (Or.inl rfl)).1,
    (normalizedEwaldTail_bounds 3 (Or.inl rfl)).2.le.trans (by norm_num)⟩

theorem Z_A2_12_tail_bound :
    0 ≤ normalizedEwaldTail 6 ∧ normalizedEwaldTail 6 ≤ 4 / 10 ^ 40 :=
  ⟨(normalizedEwaldTail_bounds 6 (Or.inr rfl)).1,
    (normalizedEwaldTail_bounds 6 (Or.inr rfl)).2.le.trans (by norm_num)⟩

def ewaldFinite (s : ℕ) : ℝ :=
  cScale ^ s / (((s - 1).factorial : ℝ) * s * (s - 1 : ℝ)) +
    (ewaldShells.map fun z => (z.2 : ℝ) * normalizedEwaldTerm s z.1).sum

theorem ewald_finite_add_tail (s : ℕ) (hs : 2 ≤ s) :
    (∑' p : A2Index, (shellQ p : ℝ)⁻¹ ^ s) = ewaldFinite s + normalizedEwaldTail s := by
  let c := Real.pi ^ s / ((s - 1).factorial : ℝ)
  have hnorm : c * (((s - 1).factorial : ℝ) * Real.pi ^ (-(s : ℤ))) = 1 := by
    unfold c
    rw [zpow_neg, zpow_natCast]
    field_simp
  have ht : Summable (fun p => normalizedEwaldTerm s (shellQ p)) :=
    (ewaldTerm_summable s hs).mul_left c
  have h := congrArg (c * ·) (ewald_identity s hs)
  rw [← mul_assoc, hnorm, one_mul, mul_add, ← tsum_mul_left] at h
  rw [h]
  change c * _ + (∑' p, normalizedEwaldTerm s (shellQ p)) = _
  rw [← ht.sum_add_tsum_compl (s := smallPoints), sum_smallPoints, ← add_assoc]
  unfold ewaldFinite normalizedEwaldTail
  congr 2
  unfold c cScale
  rw [mul_pow, div_mul_div_comm, mul_assoc ((s - 1).factorial : ℝ)]

theorem Z_A2_6_ewald_finite : Z_A2_6 = ewaldFinite 3 + normalizedEwaldTail 3 :=
  ewald_finite_add_tail 3 (by decide)

theorem Z_A2_12_ewald_finite : Z_A2_12 = ewaldFinite 6 + normalizedEwaldTail 6 :=
  ewald_finite_add_tail 6 (by decide)

end LJA2ThetaPoisson
end
