import Mathlib.Analysis.SumIntegralExpDecay
import Conjectures.LJCrystallization.Lean.LJBochnerKernel
import Conjectures.LJCrystallization.Lean.LJMod36AtomicCert
import Conjectures.LJCrystallization.Lean.LJ2DAnalyticBridgeAndUniqueness
import Conjectures.LJCrystallization.Lean.LJA2ThetaPoisson
import Conjectures.LJCrystallization.Lean.LJMod36Spectral

/-! Scaled Poisson summation and stationarity for the modulo-36 interpolation problem. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Complex Filter Set MeasureTheory LJBochnerKernel LJMod36AtomicCert
open LJ2DAnalyticBridgeAndUniqueness LJA2ThetaPoisson
open LJMod36Spectral hiding bGeom bGeom_sq bGeom_pos
open scoped Topology

namespace LJMod36PoissonDeriv

def scaledAtomFunction (k l : ℝ) (p : ℤ × ℤ) : C(Spectrum, ℂ) :=
  atomFunction k (l • unitA2Vec p)

private def dualAtom (k : ℝ) (hk : 0 < k) (x : Point2) : C(Spectrum, ℂ) :=
  exp (-(Real.pi : ℂ) * hDamp * shellParameter x) •
    transformedFunction k hDamp hk (shellParameter x)

def scaledDualAtomFunction (k l : ℝ) (hk : 0 < k) (p : ℤ × ℤ) : C(Spectrum, ℂ) :=
  ((l : ℂ)⁻¹ ^ 2) • dualAtom k hk (l⁻¹ • unitA2Vec p)

private theorem gaussian_summable {k l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    Summable (fun p => gaussian k (l • unitA2Vec p)) := by
  refine (scaled_real_gaussian_summable (mul_pos hk bGeom_pos) hl).congr ?_
  intro p
  unfold gaussian shellParameter bGeom
  congr 1
  ring

theorem scaledAtom_lattice_summable {k l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    Summable (scaledAtomFunction k l) :=
  Summable.of_norm_bounded (gaussian_summable hk hl) (fun _ => atomFunction_bound _ _)

private theorem dualAtom_summable {k l : ℝ} (hk : 0 < k) (h : k = HDamp ∨ k = hDamp)
    (hl : 0 < l) : Summable (fun p => dualAtom k hk (l • unitA2Vec p)) := by
  refine Summable.of_norm_bounded ((gaussian_summable hDamp_pos hl).mul_right
    ‖lambdaFunction k hk‖) ?_
  intro p
  rw [dualAtom, norm_smul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, ofReal_re,
    ofReal_im, neg_zero, mul_zero, zero_mul, sub_zero, add_zero, gaussian]
  exact mul_le_mul_of_nonneg_left (transformedFunction_bound hk h
    (shellParameter_nonneg _)) (Real.exp_pos _).le

theorem scaledDualAtom_lattice_summable {k l : ℝ} (hk : 0 < k)
    (h : k = HDamp ∨ k = hDamp) (hl : 0 < l) :
    Summable (scaledDualAtomFunction k l hk) :=
  (dualAtom_summable hk h (inv_pos.mpr hl)).const_smul _

private theorem primal_eval (k : ℝ) (x : Point2) (t : Spectrum) :
    atomFunction k x t = exp (-Real.pi * spectralParameter k t * (‖x‖ : ℂ) ^ 2) := by
  rw [atomFunction_apply, ← exp_add]
  congr 1
  unfold spectralParameter shellParameter LJMod36Spectral.bGeom
  push_cast
  ring

private theorem dual_eval {k : ℝ} (hk : 0 < k) (x : Point2) (t : Spectrum) :
    dualAtom k hk x t = (spectralParameter k t)⁻¹ *
      exp (-Real.pi * (spectralParameter k t)⁻¹ * (‖x‖ : ℂ) ^ 2) := by
  rw [show -Real.pi * (spectralParameter k t)⁻¹ * (‖x‖ : ℂ) ^ 2 =
      -Real.pi * (‖x‖ : ℂ) ^ 2 / spectralParameter k t by ring,
    spectral_exponent hk hDamp, spectralParameter_inv hk, exp_add,
    dualAtom, ContinuousMap.smul_apply, smul_eq_mul, transformedFunction_apply, transformedWave]
  ring

theorem scaledAtom_lattice_poisson {k l : ℝ} (hk : 0 < k)
    (h : k = HDamp ∨ k = hDamp) (hl : 0 < l) :
    ∑' p, scaledAtomFunction k l p = ∑' p, scaledDualAtomFunction k l hk p := by
  ext t
  let E : SpectralMap := ContinuousMap.evalCLM ℂ t
  change E _ = E _
  rw [E.map_tsum (scaledAtom_lattice_summable hk hl),
    E.map_tsum (scaledDualAtom_lattice_summable hk h hl)]
  simp only [E, ContinuousMap.evalCLM_apply, scaledAtomFunction, primal_eval,
    scaledDualAtomFunction, ContinuousMap.smul_apply, smul_eq_mul, dual_eval, tsum_mul_left]
  rw [scaled_complex_gaussian_poisson_norm (spectralParameter_pos hk _) hl]
  ring

theorem spectral_scaled_poisson (T : SpectralMap) {k l : ℝ} (hk : 0 < k)
    (h : k = HDamp ∨ k = hDamp) (hl : 0 < l) :
    (∑' p, T (scaledAtomFunction k l p)) = ∑' p, T (scaledDualAtomFunction k l hk p) := by
  rw [← T.map_tsum (scaledAtom_lattice_summable hk hl),
    ← T.map_tsum (scaledDualAtom_lattice_summable hk h hl), scaledAtom_lattice_poisson hk h hl]

/-! Keep both absolute convergence and the change of scale when adding or reversing pairs. -/

private def PoissonPair (f g : Point2 → ℝ) : Prop :=
  ∀ l : ℝ, 0 < l →
    Summable (fun p => f (l • unitA2Vec p)) ∧
    Summable (fun p => g (l⁻¹ • unitA2Vec p)) ∧
    (∑' p, f (l • unitA2Vec p)) = l⁻¹ ^ 2 * ∑' p, g (l⁻¹ • unitA2Vec p)

private theorem PoissonPair.add {f g f' g' : Point2 → ℝ}
    (h : PoissonPair f g) (h' : PoissonPair f' g') : PoissonPair (f + f') (g + g') := by
  intro l hl
  obtain ⟨a, b, c⟩ := h l hl
  obtain ⟨d, e, j⟩ := h' l hl
  refine ⟨a.add d, b.add e, ?_⟩
  simp only [Pi.add_apply, a.tsum_add d, b.tsum_add e, c, j, mul_add]

private theorem PoissonPair.swap {f g : Point2 → ℝ} (h : PoissonPair f g) :
    PoissonPair g f := by
  intro l hl
  have H := h l⁻¹ (inv_pos.mpr hl)
  rw [inv_inv] at H
  refine ⟨H.2.1, H.1, ?_⟩
  rw [H.2.2, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hl.ne'), one_mul]

private def damped (T : SpectralMap) (k : ℝ) (g : ℂ → C(Spectrum, ℂ)) (s : ℝ) : ℝ :=
  (exp (-(Real.pi : ℂ) * k * s) * T (g s)).re

private def radial (g : ℝ → ℝ) (x : Point2) : ℝ := g (shellParameter x)

private theorem spectralPair (T : SpectralMap) {k : ℝ} (hk : 0 < k)
    (h : k = HDamp ∨ k = hDamp) :
    PoissonPair (radial (damped T k phaseFunction))
      (radial (damped T hDamp (transformedFunction k hDamp hk))) := by
  intro l hl
  have ha := T.summable (scaledAtom_lattice_summable hk hl)
  have hb := T.summable (dualAtom_summable hk h (inv_pos.mpr hl))
  have hp := spectral_scaled_poisson T hk h hl
  simp only [scaledDualAtomFunction, map_smul, smul_eq_mul, tsum_mul_left] at hp
  have hr := congrArg Complex.re hp
  rw [Complex.re_tsum ha, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.mul_re,
    ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.re_tsum hb] at hr
  have H := And.intro (Complex.reCLM.summable ha) (And.intro (Complex.reCLM.summable hb) hr)
  simpa only [Complex.reCLM_apply, scaledAtomFunction, dualAtom, atomFunction, map_smul,
    smul_eq_mul, radial, damped] using H

private def wave (T S : SpectralMap) (k : ℝ) (hk : 0 < k) : ℝ → ℝ :=
  damped T k phaseFunction + damped S hDamp (transformedFunction k hDamp hk)

private theorem wave_poisson (T S : SpectralMap) {k : ℝ} (hk : 0 < k)
    (h : k = HDamp ∨ k = hDamp) :
    PoissonPair (radial (wave T S k hk)) (radial (wave S T k hk)) := by
  have H := (spectralPair T hk h).add (spectralPair S hk h).swap
  rw [add_comm (radial (damped T hDamp _))] at H
  exact H

/-- The undetermined barrier coefficients multiply the two copies of the product spectrum. -/
def barrierProfile (c₁ c₂ : ℝ) : ℝ → ℝ :=
  wave ((c₁ : ℂ) • spectralPCLM) ((c₂ : ℂ) • spectralPCLM) hDamp hDamp_pos

def barrierReal (c₁ c₂ : ℝ) (x : Point2) : ℝ :=
  barrierProfile c₁ c₂ (shellParameter x)

private theorem pair_decomp (a₁ a₂ : InputCoeff) :
    pairProfile a₁ a₂ =
      wave (finiteSpectral a₁.1) (finiteSpectral a₂.1) HDamp HDamp_pos +
      wave (tailSpectral a₁.2) (tailSpectral a₂.2) hDamp hDamp_pos := by
  funext s
  simp only [pairProfile, inputProfile, outputProfile, transformedInput, wave, Pi.add_apply,
    damped, mul_add, Complex.add_re]
  ring

private theorem fullPair_poisson (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) :
    PoissonPair (pairReal a₁ a₂ + barrierReal c₁ c₂) (pairReal a₂ a₁ + barrierReal c₂ c₁) := by
  have hp : PoissonPair (radial (pairProfile a₁ a₂)) (radial (pairProfile a₂ a₁)) := by
    rw [pair_decomp, pair_decomp a₂]
    exact (wave_poisson _ _ HDamp_pos (Or.inl rfl)).add (wave_poisson _ _ hDamp_pos (Or.inr rfl))
  exact hp.add (wave_poisson _ _ hDamp_pos (Or.inr rfl))

theorem fullPair_scaled_poisson (a₁ a₂ : InputCoeff) (c₁ c₂ l : ℝ) (hl : 0 < l) :
    (∑' p, (pairReal a₁ a₂ + barrierReal c₁ c₂) (l • unitA2Vec p)) =
      l⁻¹ ^ 2 * ∑' p, (pairReal a₂ a₁ + barrierReal c₂ c₁) (l⁻¹ • unitA2Vec p) :=
  (fullPair_poisson a₁ a₂ c₁ c₂ l hl).2.2

def aStar : ℝ := a_star Z_A2_6 Z_A2_12
def ℓ : ℝ := Real.sqrt bGeom * aStar
def Cpos : ℝ := Real.pi ^ 6 / (120 * ℓ ^ 12)
def Cneg : ℝ := Real.pi ^ 3 / ℓ ^ 6

def f_tot (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) (x : Point2) : ℝ :=
  V_long Cpos Cneg x + pairReal a₁ a₂ x + barrierReal c₁ c₂ x

def fhat_tot (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) (x : Point2) : ℝ :=
  W_short Cpos Cneg x + pairReal a₂ a₁ x + barrierReal c₂ c₁ x

def E_lat_fn (f : Point2 → ℝ) (l : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' v : A2Index, f (l • unitA2Vec v.1)

def R_dual_fn (fhat : Point2 → ℝ) (l : ℝ) : ℝ :=
  l⁻¹ ^ 2 * ∑' v : A2Index, fhat (l⁻¹ • unitA2Vec v.1)

private theorem split_origin (f : Point2 → ℝ) (l : ℝ)
    (h : Summable (fun p => f (l • unitA2Vec p))) :
    (∑' p, f (l • unitA2Vec p)) = f 0 + ∑' v : A2Index, f (l • unitA2Vec v.1) := by
  have h0 : unitA2Vec (0, 0) = 0 := by
    have hn := norm_unitA2Vec_sq (0, 0)
    simpa [a2QuadForm] using hn
  rw [h.tsum_eq_add_tsum_ite (0, 0), h0, smul_zero]
  congr 1
  symm
  refine (tsum_subtype {p : ℤ × ℤ | p ≠ (0, 0)} (fun p => f (l • unitA2Vec p))).trans ?_
  apply tsum_congr
  intro p
  by_cases hp : p = (0, 0) <;> simp [Set.indicator, hp]

theorem lj_magic_scaled_poisson (a₁ a₂ : InputCoeff) (c₁ c₂ l : ℝ) (hl : 0 < l) :
    f_tot a₁ a₂ c₁ c₂ 0 + 2 * E_lat_fn (f_tot a₁ a₂ c₁ c₂) l =
      l⁻¹ ^ 2 * fhat_tot a₁ a₂ c₁ c₂ 0 + R_dual_fn (fhat_tot a₁ a₂ c₁ c₂) l := by
  have hv : PoissonPair (V_long Cpos Cneg) (W_short Cpos Cneg) :=
    fun t ht => ⟨V_long_lattice_summable _ _ _ ht, W_short_lattice_summable _ _ _
      (inv_pos.mpr ht), V_long_W_short_scaled_poisson _ _ _ ht⟩
  have H : PoissonPair (f_tot a₁ a₂ c₁ c₂) (fhat_tot a₁ a₂ c₁ c₂) := by
    have h := hv.add (fullPair_poisson a₁ a₂ c₁ c₂)
    rw [← add_assoc, ← add_assoc] at h
    exact h
  obtain ⟨ha, hb, hp⟩ := H l hl
  rw [split_origin _ _ ha, split_origin _ _ hb, mul_add] at hp
  unfold E_lat_fn R_dual_fn
  rw [← mul_assoc, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
  exact hp

/-! Radial derivatives. A fourth inverse power in the shell variable leaves three
inverse powers after differentiating the scale. -/

private def Decay (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
    DifferentiableAt ℝ g s ∧ ‖deriv g s‖ ≤ C * s⁻¹ ^ 4

private theorem Decay.add {g h : ℝ → ℝ} (hg : Decay g) (hh : Decay h) : Decay (g + h) := by
  obtain ⟨C, hC, hg⟩ := hg
  obtain ⟨D, hD, hh⟩ := hh
  refine ⟨C + D, add_nonneg hC hD, fun s hs => ?_⟩
  obtain ⟨hg', hgb⟩ := hg s hs
  obtain ⟨hh', hhb⟩ := hh s hs
  refine ⟨hg'.add hh', ?_⟩
  rw [deriv_add hg' hh', add_mul]
  exact (norm_add_le _ _).trans (add_le_add hgb hhb)

private theorem exp_decay {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Real.exp (-c * s) ≤ (24 / c ^ 4) * s⁻¹ ^ 4 := by
  have h := Real.pow_div_factorial_le_exp (c * s) (mul_pos hc hs).le 4
  norm_num [Nat.factorial] at h
  rw [neg_mul, Real.exp_neg]
  refine (inv_anti₀ (by positivity) h).trans_eq ?_
  field_simp

private theorem damped_decay (T : SpectralMap) {k : ℝ} (hk : 0 < k)
    (g : ℂ → C(Spectrum, ℂ)) (d : C(Spectrum, ℂ))
    (hd : ∀ z, HasDerivAt g (g z * d) z) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s : ℝ, 0 < s → ‖g s‖ ≤ M) : Decay (damped T k g) := by
  let c := Real.pi * k
  have hc : 0 < c := mul_pos Real.pi_pos hk
  let D := ‖T‖ * (M * ‖d‖) + c * (‖T‖ * M)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D * (24 / c ^ 4), by positivity, fun s hs => ?_⟩
  have ht : HasDerivAt (fun z => T (g z)) (T (g s * d)) (s : ℂ) :=
    T.hasFDerivAt.comp_hasDerivAt _ (hd _)
  have hder : HasDerivAt (damped T k g)
      (exp (-(Real.pi : ℂ) * k * s) * (T (g s * d) - (c : ℂ) * T (g s))).re s := by
    refine HasDerivAt.real_of_complex (e := fun z => exp (-(Real.pi : ℂ) * k * z) * T (g z)) ?_
    refine ((((hasDerivAt_id' (s : ℂ)).const_mul (-(Real.pi : ℂ) * k)).cexp).mul ht).congr_deriv ?_
    unfold c
    push_cast
    ring
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp, mul_comm, mul_assoc D]
  have he : (-(Real.pi : ℂ) * k * s).re = -c * s := by simp [c]
  rw [he]
  refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
    (exp_decay hc hs) (Real.exp_pos _).le hD
  · exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb s hs) (norm_nonneg _)))
      (norm_nonneg _))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb s hs) (norm_nonneg _))) hc.le

private theorem wave_decay (T S : SpectralMap) {k : ℝ} (hk : 0 < k)
    (h : k = HDamp ∨ k = hDamp) : Decay (wave T S k hk) := by
  refine (damped_decay T hk phaseFunction frequencyFunction phaseFunction_hasDerivAt
    zero_le_one ?_).add (damped_decay S hDamp_pos _ _ (transformedFunction_hasDerivAt k hDamp hk)
      (norm_nonneg (lambdaFunction k hk)) (fun _ hs => transformedFunction_bound hk h hs.le))
  intro s _
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro t
  change ‖exp (I * Real.pi * (t.val : ℂ) * s)‖ ≤ 1
  simp [Complex.norm_exp]

private theorem pair_decay (a₁ a₂ : InputCoeff) : Decay (pairProfile a₁ a₂) := by
  rw [pair_decomp]
  exact (wave_decay _ _ HDamp_pos (Or.inl rfl)).add (wave_decay _ _ hDamp_pos (Or.inr rfl))

private theorem barrier_decay (c₁ c₂ : ℝ) : Decay (barrierProfile c₁ c₂) :=
  wave_decay _ _ hDamp_pos (Or.inr rfl)

/-! Both Laplace integrals are differentiated on (0,1). Inverting the variable
in the short-range term makes its differentiated weight bounded even at zero. -/

private def laplace (w r : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, w t * Real.exp (-r t * s)

private def laplaceD (w r : ℝ → ℝ) (s t : ℝ) : ℝ :=
  w t * (-r t) * Real.exp (-r t * s)

private theorem laplaceD_norm (w r : ℝ → ℝ) (s t : ℝ) (hr : 0 ≤ r t) :
    ‖laplaceD w r s t‖ = |w t| * r t * Real.exp (-r t * s) := by
  rw [laplaceD, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hr,
    abs_of_pos (Real.exp_pos _)]

private theorem laplace_hasDerivAt (w r : ℝ → ℝ) (hw : Measurable w) (hr : Measurable r)
    {K L : ℝ} (hb : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ r t ∧ |w t| ≤ K ∧ |w t| * r t ≤ L)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (laplaceD w r s) (Ioo 0 1) ∧
    HasDerivAt (laplace w r) (∫ t in Ioo (0 : ℝ) 1, laplaceD w r s t) s := by
  have he (t x : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) :
      Real.exp (-r t * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hb t ht).1) hx.le)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => w t * Real.exp (-r t * x)) (F' := laplaceD w r)
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (bound := fun _ => L) (Ioi_mem_nhds hs)
    (.of_forall fun _ => by fun_prop) ?_ (by unfold laplaceD; fun_prop) ?_
    (integrableOn_const measure_Ioo_lt_top.ne) ?_
  · refine (integrableOn_const (μ := volume) (s := Ioo (0 : ℝ) 1)
      (C := K) measure_Ioo_lt_top.ne).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (he t s ht hs)).trans (hb t ht).2.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro x hx
    rw [laplaceD_norm w r x t (hb t ht).1]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hb t ht).1)
      (he t x ht hx)).trans (hb t ht).2.2
  · filter_upwards with t
    intro x _
    refine ((((hasDerivAt_id' x).const_mul (-r t)).exp).const_mul (w t)).congr_deriv ?_
    unfold laplaceD
    ring

def VProfile (A B : ℝ) : ℝ → ℝ := laplace (wTilde A B) (fun t => cScale * t)

def VShortProfile (A B s : ℝ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), wTilde A B t * Real.exp (-(Real.pi / bGeom) * s * t)

def WProfile (A B s : ℝ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), wTilde A B t⁻¹ / t * Real.exp (-(Real.pi / bGeom) * s * t)

private theorem scale_shell (x : Point2) (t : ℝ) :
    -(cScale * t) * shellParameter x = -Real.pi * t * ‖x‖ ^ 2 := by
  change -(cScale * t) * (bGeom * ‖x‖ ^ 2) = _
  rw [cScale_eq]
  field_simp [bGeom_pos.ne']

theorem V_long_eq_profile (A B : ℝ) (x : Point2) :
    V_long A B x = VProfile A B (shellParameter x) := by
  simp only [VProfile, laplace, scale_shell, V_long]

theorem W_short_eq_profile (A B : ℝ) (x : Point2) :
    W_short A B x = WProfile A B (shellParameter x) := by
  have h (t : ℝ) : -(Real.pi / bGeom) * shellParameter x * t = -Real.pi * t * ‖x‖ ^ 2 := by
    rw [← cScale_eq, ← scale_shell]
    ring
  simp only [W_short, WProfile, h]

private theorem WProfile_laplace (A B : ℝ) :
    WProfile A B = laplace (fun t => wTilde A B t / t) (fun t => cScale * t⁻¹) := by
  funext s
  have hset : (fun t : ℝ => t⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (one_lt_inv₀ hu.1).mpr hu.2
    · intro ht
      exact ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩
  rw [WProfile, ← hset, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht => (hasDerivAt_inv ht.1.ne').hasDerivWithinAt) inv_injective.injOn, laplace]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)),
    inv_inv, ← cScale_eq, show -(cScale * t⁻¹) * s = -cScale * s * t⁻¹ by ring]
  field_simp [ht.1.ne']

private theorem weight_le (A B t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |wTilde A B t| ≤ (|A| + |B|) * t ^ 2 := by
  have ht0 := ht.1.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg ht0, add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht0 ht.2.le (by decide : 2 ≤ 5)) (abs_nonneg A)) _

private theorem v_weight_le (A B t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |wTilde A B t| * (cScale * t) ≤ (|A| + |B|) * cScale * t ^ 3 := by
  refine (mul_le_mul_of_nonneg_right (weight_le A B t ht) (mul_pos cScale_pos ht.1).le).trans_eq ?_
  ring

private theorem w_weight_le (A B t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |wTilde A B t / t| * (cScale * t⁻¹) ≤ (|A| + |B|) * cScale := by
  rw [abs_div, abs_of_pos ht.1]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (weight_le A B t ht) ht.1.le)
    (mul_pos cScale_pos (inv_pos.mpr ht.1)).le).trans_eq ?_
  field_simp [ht.1.ne']

private theorem v_derivative (A B : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (laplaceD (wTilde A B) (fun t => cScale * t) s) (Ioo 0 1) ∧
    HasDerivAt (VProfile A B)
      (∫ t in Ioo (0 : ℝ) 1, laplaceD (wTilde A B) (fun u => cScale * u) s t) s := by
  refine laplace_hasDerivAt _ _ (by unfold wTilde; fun_prop) (by fun_prop)
    (K := |A| + |B|) (L := (|A| + |B|) * cScale) ?_ hs
  intro t ht
  refine ⟨(mul_pos cScale_pos ht.1).le, (weight_le _ _ _ ht).trans ?_,
    (v_weight_le _ _ _ ht).trans ?_⟩
  · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1.le ht.2.le)
  · exact mul_le_of_le_one_right (mul_nonneg (by positivity) cScale_pos.le)
      (pow_le_one₀ ht.1.le ht.2.le)

private theorem w_derivative (A B : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (WProfile A B) (∫ t in Ioo (0 : ℝ) 1,
      laplaceD (fun u => wTilde A B u / u) (fun u => cScale * u⁻¹) s t) s := by
  rw [WProfile_laplace]
  refine (laplace_hasDerivAt (fun u => wTilde A B u / u) (fun u => cScale * u⁻¹)
    (by unfold wTilde; fun_prop) (by fun_prop) (K := |A| + |B|)
    (L := (|A| + |B|) * cScale) ?_ hs).2
  intro t ht
  refine ⟨(mul_pos cScale_pos (inv_pos.mpr ht.1)).le, ?_, w_weight_le A B t ht⟩
  rw [abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
  exact (weight_le A B t ht).trans (mul_le_mul_of_nonneg_left
    (sq_le ht.1.le ht.2.le) (by positivity))

private theorem v_decay (A B : ℝ) : Decay (VProfile A B) := by
  let K := (|A| + |B|) * cScale
  have hc := cScale_pos
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K * (6 / cScale ^ 4), by positivity, fun s hs => ?_⟩
  obtain ⟨hi, hd⟩ := v_derivative A B hs
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  let m := fun t : ℝ => t ^ 3 * Real.exp (-(cScale * s * t))
  have hm : IntegrableOn (fun t => K * m t) (Ioo (0 : ℝ) 1) :=
    ((show Continuous (fun t => K * m t) by unfold m; fun_prop).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hmoment : (∫ t in Ioo (0 : ℝ) 1, m t) ≤ 6 / (cScale * s) ^ 4 := by
    have h := intervalIntegral_pow_mul_exp_neg_le (k := 3) zero_le_one (mul_pos hc hs)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
    norm_num [Nat.factorial] at h
    exact h
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hi.norm hm
    measurableSet_Ioo ?_).trans ?_)
  · intro t ht
    rw [laplaceD_norm _ _ _ _ (mul_pos hc ht.1).le]
    change _ ≤ K * m t
    rw [show -(cScale * t) * s = -(cScale * s * t) by ring]
    unfold m
    rw [← mul_assoc K]
    exact mul_le_mul_of_nonneg_right (v_weight_le A B t ht) (Real.exp_pos _).le
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hmoment hK).trans_eq ?_
    ring

private theorem w_decay (A B : ℝ) : Decay (WProfile A B) := by
  let K := (|A| + |B|) * cScale
  have hc := cScale_pos
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K * (24 / cScale ^ 4), by positivity, fun s hs => ?_⟩
  have hd := w_derivative A B hs
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  refine (norm_setIntegral_le_of_norm_le_const (C := K * Real.exp (-cScale * s))
    measure_Ioo_lt_top ?_).trans ?_
  · intro t ht
    have ht' := inv_pos.mpr ht.1
    rw [laplaceD_norm _ (fun u => cScale * u⁻¹) s t (mul_pos hc ht').le]
    refine mul_le_mul (w_weight_le A B t ht) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hK
    exact mul_le_mul_of_nonneg_right (neg_le_neg
      (le_mul_of_one_le_right hc.le ((one_le_inv₀ ht.1).mpr ht.2.le))) hs.le
  · rw [Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one, mul_one, mul_assoc K (24 / _)]
    exact mul_le_mul_of_nonneg_left (exp_decay hc hs) hK

/-! Uniform majorants for both changes of scale on the same open interval. -/

private def ScaleBounds (L dL : ℝ → ℝ) : Prop :=
  L 1 = 1 ∧ ∀ l ∈ Ioo (1 / 2 : ℝ) 2,
    HasDerivAt L (dL l) l ∧ 1 / 4 ≤ L l ∧ |dL l| ≤ 16

private theorem direct_scale : ScaleBounds (fun l => l ^ 2) (fun l => 2 * l) := by
  refine ⟨one_pow _, fun l hl => ?_⟩
  obtain ⟨h, h'⟩ := hl
  exact ⟨by simpa using! (hasDerivAt_id' l).pow 2, by nlinarith,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem inverse_scale : ScaleBounds (fun l => l⁻¹ ^ 2) (fun l => -2 * l⁻¹ ^ 3) := by
  refine ⟨by norm_num, fun l hl => ?_⟩
  obtain ⟨h, h'⟩ := hl
  have hp : 0 < l := by linarith
  have hi : 1 / 2 < l⁻¹ := by rw [one_div]; exact (inv_lt_inv₀ (by norm_num) hp).mpr h'
  have hu : l⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ hp]; linarith
  refine ⟨((hasDerivAt_inv hp.ne').pow 2).congr_deriv ?_, by nlinarith, ?_⟩
  · norm_num
    ring
  · rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hp)]
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [pow_le_pow_left₀ (inv_pos.mpr hp).le hu.le 3]

private theorem shell_pos (v : A2Index) : 0 < (shellQ v : ℝ) := by
  exact_mod_cast shellQ_pos v

private theorem shell_scaled (l : ℝ) (v : A2Index) :
    shellParameter (l • unitA2Vec v.1) = l ^ 2 * (shellQ v : ℝ) := by
  have h : shellParameter (unitA2Vec v.1) = (shellQ v : ℝ) := shellParameter_unitA2Vec _
  rw [← h]
  unfold shellParameter
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem scale_bound {C q u du y : ℝ} (hC : 0 ≤ C) (hq : 0 < q)
    (hu : 1 / 4 ≤ u) (hd : |du| ≤ 16) (hy : ‖y‖ ≤ C * (u * q)⁻¹ ^ 4) :
    ‖y * (du * q)‖ ≤ (C * 4 ^ 4 * 16) * q⁻¹ ^ 3 := by
  have hu' : 0 < u := by linarith
  have hi : u⁻¹ ≤ 4 := by rw [inv_le_iff_one_le_mul₀ hu']; linarith
  have hb : (u * q)⁻¹ ≤ 4 * q⁻¹ := by
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_right hi (inv_pos.mpr hq).le
  rw [norm_mul, norm_mul, Real.norm_eq_abs du, Real.norm_of_nonneg hq.le]
  refine (mul_le_mul (hy.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hb 4) hC)) (mul_le_mul_of_nonneg_right hd hq.le)
      (by positivity) (by positivity)).trans_eq ?_
  field_simp

private theorem scaled_tsum {g L dL : ℝ → ℝ} (hg : Decay g) (hL : ScaleBounds L dL)
    (h0 : Summable (fun v : A2Index => g (shellQ v))) :
    HasDerivAt (fun l => ∑' v : A2Index, g (L l * shellQ v))
      (∑' v : A2Index, deriv g (shellQ v) * (dL 1 * shellQ v)) 1 := by
  obtain ⟨C, hC, h⟩ := hg
  have h1 : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  have hpos (v : A2Index) (l : ℝ) (hl : l ∈ Ioo (1 / 2 : ℝ) 2) :
      0 < L l * (shellQ v : ℝ) :=
    mul_pos (lt_of_lt_of_le (by norm_num) (hL.2 l hl).2.1) (shell_pos v)
  have hu : Summable (fun v : A2Index => (C * 4 ^ 4 * 16) * (shellQ v : ℝ)⁻¹ ^ 3) :=
    Z_A2_6_summable.mul_left _
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (g := fun v l => g (L l * (shellQ v : ℝ)))
    (g' := fun v l => deriv g (L l * (shellQ v : ℝ)) * (dL l * (shellQ v : ℝ)))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun v l hl => (h _ (hpos v l hl)).1.hasDerivAt.comp l
      ((hL.2 l hl).1.mul_const (shellQ v : ℝ)))
    (fun v l hl => scale_bound hC (shell_pos v) (hL.2 l hl).2.1 (hL.2 l hl).2.2
      (h _ (hpos v l hl)).2)
    h1 (by simpa only [hL.1, one_mul] using h0) h1
  simpa only [hL.1, one_mul] using hsum

/-! The correction is written in real coordinates so that the interpolation
equations only involve the real radial profiles. -/

def correction (a₁ a₂ : InputCoeff) (c₁ c₂ s : ℝ) : ℝ :=
  pairProfile a₁ a₂ s + Real.exp (-Real.pi * hDamp * s) *
    (c₁ * (spectralPCLM (phaseFunction s)).re +
      c₂ * (spectralPCLM (transformedFunction hDamp hDamp hDamp_pos s)).re)

theorem correction_eq (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) :
    correction a₁ a₂ c₁ c₂ = pairProfile a₁ a₂ + barrierProfile c₁ c₂ := by
  funext s
  simp only [correction, barrierProfile, wave, Pi.add_apply, damped, smul_apply, smul_eq_mul,
    ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, re_ofReal_mul, mul_add]

def fProfile (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) : ℝ → ℝ :=
  VProfile Cpos Cneg + correction a₁ a₂ c₁ c₂

def fhatProfile (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) : ℝ → ℝ :=
  WProfile Cpos Cneg + correction a₂ a₁ c₂ c₁

theorem f_tot_eq_profile (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) (x : Point2) :
    f_tot a₁ a₂ c₁ c₂ x = fProfile a₁ a₂ c₁ c₂ (shellParameter x) := by
  rw [f_tot, V_long_eq_profile, pairReal_eq_profile, barrierReal, add_assoc,
    fProfile, correction_eq]
  rfl

theorem fhat_tot_eq_profile (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) (x : Point2) :
    fhat_tot a₁ a₂ c₁ c₂ x = fhatProfile a₁ a₂ c₁ c₂ (shellParameter x) := by
  rw [fhat_tot, W_short_eq_profile, pairReal_eq_profile, barrierReal, add_assoc,
    fhatProfile, correction_eq]
  rfl

private theorem correction_decay (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) :
    Decay (correction a₁ a₂ c₁ c₂) := by
  rw [correction_eq]
  exact (pair_decay a₁ a₂).add (barrier_decay c₁ c₂)

private theorem correction_diff (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (correction a₁ a₂ c₁ c₂) s := by
  obtain ⟨_, _, hb⟩ := barrier_decay c₁ c₂
  rw [correction_eq]
  exact (pairProfile_hasDerivAt a₁ a₂ s).differentiableAt.add (hb s hs).1

def ljProfile (s : ℝ) : ℝ := ljPotential (ℓ * Real.sqrt (s / bGeom))

private theorem aStar_pos : 0 < aStar :=
  Real.rpow_pos_of_pos (div_pos Z_A2_12_pos Z_A2_6_pos) _

private theorem ell_pos : 0 < ℓ := mul_pos (Real.sqrt_pos.mpr bGeom_pos) aStar_pos

private theorem ljProfile_formula {s : ℝ} (hs : 0 < s) :
    ljProfile s = aStar⁻¹ ^ 12 * s⁻¹ ^ 6 - 2 * aStar⁻¹ ^ 6 * s⁻¹ ^ 3 := by
  have hb := bGeom_pos
  have hp : (ℓ * Real.sqrt (s / bGeom)) ^ 2 = aStar ^ 2 * s := by
    change (Real.sqrt bGeom * aStar * Real.sqrt (s / bGeom)) ^ 2 = _
    rw [mul_pow, mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt (div_pos hs hb).le]
    field_simp
  unfold ljProfile ljPotential
  rw [show (ℓ * Real.sqrt (s / bGeom))⁻¹ ^ 12 =
        ((ℓ * Real.sqrt (s / bGeom))⁻¹ ^ 2) ^ 6 by ring,
      show (ℓ * Real.sqrt (s / bGeom))⁻¹ ^ 6 =
        ((ℓ * Real.sqrt (s / bGeom))⁻¹ ^ 2) ^ 3 by ring, inv_pow, hp]
  ring

private theorem ljProfile_derivative {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ ljProfile s ∧
    deriv ljProfile s * (2 * s) =
      -12 * aStar⁻¹ ^ 12 * s⁻¹ ^ 6 + 12 * aStar⁻¹ ^ 6 * s⁻¹ ^ 3 := by
  have hi := hasDerivAt_inv hs.ne'
  have h := ((hi.pow 6).const_mul (aStar⁻¹ ^ 12)).sub ((hi.pow 3).const_mul (2 * aStar⁻¹ ^ 6))
  have he : ljProfile =ᶠ[𝓝 s] (fun x : ℝ =>
      aStar⁻¹ ^ 12 * x⁻¹ ^ 6 - 2 * aStar⁻¹ ^ 6 * x⁻¹ ^ 3) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx using ljProfile_formula hx
  have hd := h.congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  norm_num
  field_simp
  ring

private theorem ljProfile_sum : HasSum (fun v : A2Index => ljProfile (shellQ v))
    (2 * e_tri Z_A2_6 Z_A2_12) := by
  have h := (Z_A2_12_summable.hasSum.mul_left (aStar⁻¹ ^ 12)).sub
    (Z_A2_6_summable.hasSum.mul_left (2 * aStar⁻¹ ^ 6))
  have he : e_lat Z_A2_6 Z_A2_12 aStar = e_tri Z_A2_6 Z_A2_12 :=
    (a2_optimal_scaling_energy _ _ Z_A2_6_pos Z_A2_12_pos).2.1
  rw [← he]
  convert h using 1
  · funext v
    exact ljProfile_formula (shell_pos v)
  · unfold e_lat Z_A2_6 Z_A2_12
    ring

private theorem ljProfile_slope_sum :
    (∑' v : A2Index, deriv ljProfile (shellQ v) * (2 * (shellQ v : ℝ))) = 0 := by
  have h := (Z_A2_12_summable.hasSum.mul_left (-12 * aStar⁻¹ ^ 12)).add
    (Z_A2_6_summable.hasSum.mul_left (12 * aStar⁻¹ ^ 6))
  have hpow : aStar ^ 6 = Z_A2_12 / Z_A2_6 := by
    simpa [aStar, a_star, one_div] using
      (Real.rpow_inv_natCast_pow (div_pos Z_A2_12_pos Z_A2_6_pos).le (by decide : 6 ≠ 0))
  have hbal : Z_A2_12 * aStar⁻¹ ^ 6 = Z_A2_6 := by
    rw [inv_pow, hpow, inv_div]
    field_simp [Z_A2_12_pos.ne']
  refine (tsum_congr (fun v => (ljProfile_derivative (shell_pos v)).2)).trans (h.tsum_eq.trans ?_)
  change -12 * aStar⁻¹ ^ 12 * Z_A2_12 + 12 * aStar⁻¹ ^ 6 * Z_A2_6 = 0
  linear_combination -12 * aStar⁻¹ ^ 6 * hbal

theorem hasDerivAt_E_lat_at_one (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ)
    (h_primal_val : ∀ v : A2Index, fProfile a₁ a₂ c₁ c₂ (shellQ v) = ljProfile (shellQ v))
    (h_primal_deriv : ∀ v : A2Index,
      deriv (fProfile a₁ a₂ c₁ c₂) (shellQ v) = deriv ljProfile (shellQ v)) :
    E_lat_fn (f_tot a₁ a₂ c₁ c₂) 1 = e_tri Z_A2_6 Z_A2_12 ∧
    HasDerivAt (E_lat_fn (f_tot a₁ a₂ c₁ c₂)) 0 1 := by
  have h0 : HasSum (fun v : A2Index => fProfile a₁ a₂ c₁ c₂ (shellQ v))
      (2 * e_tri Z_A2_6 Z_A2_12) := ljProfile_sum.congr_fun h_primal_val
  have h := scaled_tsum ((v_decay Cpos Cneg).add (correction_decay a₁ a₂ c₁ c₂))
    direct_scale h0.summable
  have he : E_lat_fn (f_tot a₁ a₂ c₁ c₂) = fun l =>
      (1 / 2 : ℝ) * ∑' v : A2Index, fProfile a₁ a₂ c₁ c₂ (l ^ 2 * shellQ v) := by
    funext l
    simp only [E_lat_fn, f_tot_eq_profile, shell_scaled]
  rw [he]
  constructor
  · simp only [one_pow, one_mul, h0.tsum_eq]
    ring
  · refine (h.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    change (1 / 2 : ℝ) * (∑' v : A2Index,
      deriv (fProfile a₁ a₂ c₁ c₂) (shellQ v) * (2 * 1 * (shellQ v : ℝ))) = 0
    simp only [h_primal_deriv, mul_one, ljProfile_slope_sum, mul_zero]

theorem hasDerivAt_R_dual_at_one (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ)
    (h_dual_val : ∀ v : A2Index, fhatProfile a₁ a₂ c₁ c₂ (shellQ v) = 0)
    (h_dual_deriv : ∀ v : A2Index, deriv (fhatProfile a₁ a₂ c₁ c₂) (shellQ v) = 0) :
    R_dual_fn (fhat_tot a₁ a₂ c₁ c₂) 1 = 0 ∧
    HasDerivAt (R_dual_fn (fhat_tot a₁ a₂ c₁ c₂)) 0 1 := by
  let g := fhatProfile a₁ a₂ c₁ c₂
  let S := fun l : ℝ => ∑' v : A2Index, g (l⁻¹ ^ 2 * shellQ v)
  have hz : S 1 = 0 := by simp only [S, g, inv_one, one_pow, one_mul, h_dual_val, tsum_zero]
  have h0 : Summable (fun v : A2Index => g (shellQ v)) := by
    simp only [g, h_dual_val, summable_zero]
  have h : HasDerivAt S 0 1 := by
    have hd : Decay g := (w_decay Cpos Cneg).add (correction_decay a₂ a₁ c₂ c₁)
    refine (scaled_tsum hd inverse_scale h0).congr_deriv ?_
    simp only [g, h_dual_deriv, zero_mul, tsum_zero]
  have he : R_dual_fn (fhat_tot a₁ a₂ c₁ c₂) = fun l => l⁻¹ ^ 2 * S l := by
    funext l
    simp only [R_dual_fn, fhat_tot_eq_profile, shell_scaled, S, g]
  rw [he]
  refine ⟨by simp only [hz, mul_zero], ?_⟩
  exact (((hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).pow 2).mul h).congr_deriv
    (by rw [hz, mul_zero, mul_zero, add_zero])

/-! Interpolation is only required at the positive modulo-36 nodes.
The short-range targets use the original integral variable on (1,∞). -/

theorem ljProfile_split {s : ℝ} (hs : 0 < s) :
    VProfile Cpos Cneg s + VShortProfile Cpos Cneg s = ljProfile s := by
  have hp := div_pos hs bGeom_pos
  have h (t : ℝ) : -Real.pi * t * (s / bGeom) = -(Real.pi / bGeom) * s * t := by ring
  have h' (t : ℝ) : -(cScale * t) * s = -(Real.pi / bGeom) * s * t := by
    rw [cScale_eq]
    ring
  rw [ljProfile, ← lj_laplace_split ell_pos (Real.sqrt_pos.mpr hp)]
  simp only [Vlong, Vshort, Real.sq_sqrt hp.le, integral_Ioc_eq_integral_Ioo,
    VProfile, VShortProfile, laplace, wTilde, Cpos, Cneg, laplaceWeight, h, h']

private theorem primal_hermite (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) {s : ℝ} (hs : 0 < s)
    (h : correction a₁ a₂ c₁ c₂ s = VShortProfile Cpos Cneg s ∧
      deriv (correction a₁ a₂ c₁ c₂) s = deriv (VShortProfile Cpos Cneg) s) :
    fProfile a₁ a₂ c₁ c₂ s = ljProfile s ∧
    deriv (fProfile a₁ a₂ c₁ c₂) s = deriv ljProfile s := by
  have hv := (v_derivative Cpos Cneg hs).2.differentiableAt
  have he : VShortProfile Cpos Cneg =ᶠ[𝓝 s] ljProfile - VProfile Cpos Cneg := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [Pi.sub_apply, ← ljProfile_split hx, add_sub_cancel_left]
  constructor
  · rw [fProfile, Pi.add_apply, h.1, ljProfile_split hs]
  · rw [fProfile, deriv_add hv (correction_diff _ _ _ _ hs), h.2,
      he.deriv_eq, deriv_sub (ljProfile_derivative hs).1 hv, add_sub_cancel]

private theorem dual_hermite (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ) {s : ℝ} (hs : 0 < s)
    (h : correction a₂ a₁ c₂ c₁ s = -WProfile Cpos Cneg s ∧
      deriv (correction a₂ a₁ c₂ c₁) s = -deriv (WProfile Cpos Cneg) s) :
    fhatProfile a₁ a₂ c₁ c₂ s = 0 ∧ deriv (fhatProfile a₁ a₂ c₁ c₂) s = 0 := by
  constructor
  · rw [fhatProfile, Pi.add_apply, h.1, add_neg_cancel]
  · rw [fhatProfile, deriv_add (w_derivative Cpos Cneg hs).differentiableAt
      (correction_diff _ _ _ _ hs), h.2, add_neg_cancel]

private def shellNode (v : A2Index) : Node :=
  ⟨shellQ v, shellQ_pos v, a2QuadForm_mod_36 v.1.1 v.1.2⟩

/-- A value and first derivative at every node suffice. No origin equation,
lattice-sum identity or differentiability hypothesis is required. -/
theorem lj_poisson_zero_gap_of_hermite (a₁ a₂ : InputCoeff) (c₁ c₂ : ℝ)
    (h_primal : ∀ n : Node,
      correction a₁ a₂ c₁ c₂ n.val = VShortProfile Cpos Cneg n.val ∧
      deriv (correction a₁ a₂ c₁ c₂) n.val = deriv (VShortProfile Cpos Cneg) n.val)
    (h_dual : ∀ n : Node,
      correction a₂ a₁ c₂ c₁ n.val = -WProfile Cpos Cneg n.val ∧
      deriv (correction a₂ a₁ c₂ c₁) n.val = -deriv (WProfile Cpos Cneg) n.val) :
    fhat_tot a₁ a₂ c₁ c₂ 0 = 0 ∧
      -(1 / 2 : ℝ) * f_tot a₁ a₂ c₁ c₂ 0 = e_tri Z_A2_6 Z_A2_12 := by
  have hp (v : A2Index) := primal_hermite a₁ a₂ c₁ c₂ (shell_pos v) (h_primal (shellNode v))
  have hq (v : A2Index) := dual_hermite a₁ a₂ c₁ c₂ (shell_pos v) (h_dual (shellNode v))
  obtain ⟨he, hE⟩ := hasDerivAt_E_lat_at_one a₁ a₂ c₁ c₂ (fun v => (hp v).1) (fun v => (hp v).2)
  obtain ⟨hz, hd⟩ := hasDerivAt_R_dual_at_one a₁ a₂ c₁ c₂ (fun v => (hq v).1) (fun v => (hq v).2)
  exact poisson_equilibrium_zero_gap _ _ _ _ hE he (lj_magic_scaled_poisson a₁ a₂ c₁ c₂) hz hd

end LJMod36PoissonDeriv

end
