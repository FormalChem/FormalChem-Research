module

public import Mathlib.Analysis.Real.Pi.Bounds
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBochnerKernel
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36AtomicCert
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJ2DAnalyticBridgeAndUniqueness
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Spectral

@[expose] public section




/-!
The block system uses coefficients of the raw cardinals. In particular the
origin column is A₀, whose jet is (Q₀, Q₀ D₀). The unit jet coordinates used
by LJMod36Spectral.pairReal have a different origin column.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Filter Set MeasureTheory LJBochnerKernel LJMod36AtomicCert
  LJ2DAnalyticBridgeAndUniqueness LJMod36Spectral
open scoped Topology FourierTransform ComplexConjugate

namespace LJMod36Operators

set_option synthInstance.maxHeartbeats 60000


abbrev Waves := C(Spectrum, ℂ)

def weight (v s : ℝ) := Real.exp (Real.pi * v * s)

def direct (S : SpectralMap) (s : ℝ) := (S (phaseFunction s)).re

def dual (S : SpectralMap) (k v : ℝ) (hk : 0 < k) (s : ℝ) :=
  (S (transformedFunction k v hk s)).re

def damp (k s : ℝ) := Real.exp (-Real.pi * k * s)

def inAtom (S : SpectralMap) (k : ℝ) (x : Point2) : ℂ :=
  exp (-(Real.pi:ℂ)*k*shellParameter x) * S (phaseFunction (shellParameter x))

def outAtom (S : SpectralMap) (k : ℝ) (hk : 0 < k) (x : Point2) : ℂ :=
  exp (-(Real.pi:ℂ)*hDamp*shellParameter x) *
    S (transformedFunction k hDamp hk (shellParameter x))

def barrierInput (c : ℝ) := inAtom ((c:ℂ) • spectralPCLM) hDamp

def barrierOutput (c : ℝ) := outAtom ((c:ℂ) • spectralPCLM) hDamp hDamp_pos

theorem barrierInput_eq (c : ℝ) (x : Point2) :
    barrierInput c x = (c:ℂ) * exp (-(Real.pi:ℂ)*hDamp*shellParameter x) *
      spectralPCLM (phaseFunction (shellParameter x)) := by
  simp only [barrierInput, inAtom, smul_apply, smul_eq_mul]
  ring

theorem barrierOutput_eq (c : ℝ) (x : Point2) :
    barrierOutput c x = (c:ℂ) * exp (-(Real.pi:ℂ)*hDamp*shellParameter x) *
      spectralPCLM (transformedFunction hDamp hDamp hDamp_pos (shellParameter x)) := by
  simp only [barrierOutput, outAtom, smul_apply, smul_eq_mul]
  ring

def fullPairReal (a b : InputCoeff) (c d : ℝ) (x : Point2) :=
  pairReal a b x + (barrierInput c x + barrierOutput d x).re

def fullPairProfile (a b : InputCoeff) (c d s : ℝ) :=
  pairProfile a b s + damp hDamp s *
    (c * direct spectralPCLM s + d * dual spectralPCLM hDamp hDamp hDamp_pos s)

theorem fullPairReal_eq_profile (a b : InputCoeff) (c d : ℝ) (x : Point2) :
    fullPairReal a b c d x = fullPairProfile a b c d (shellParameter x) := by
  simp only [fullPairReal, fullPairProfile, pairReal_eq_profile, barrierInput, barrierOutput,
    inAtom, outAtom, direct, dual, damp, smul_apply, smul_eq_mul,
    ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, add_re, re_ofReal_mul, mul_add]

theorem fullPairReal_radial (a b : InputCoeff) (c d : ℝ) (x y : Point2) (h : ‖x‖ = ‖y‖) :
    fullPairReal a b c d x = fullPairReal a b c d y := by
  simp only [fullPairReal_eq_profile, shellParameter, h]

theorem direct_smooth (S : SpectralMap) {n : WithTop ℕ∞} : ContDiff ℝ n (direct S) :=
  Complex.reCLM.contDiff.comp (((S.differentiable.comp differentiable_phaseFunction).contDiff
    |>.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

theorem dual_smooth (S : SpectralMap) {k : ℝ} (v : ℝ) (hk : 0 < k) {n : WithTop ℕ∞} :
    ContDiff ℝ n (dual S k v hk) :=
  Complex.reCLM.contDiff.comp (((S.differentiable.comp
    (differentiable_transformedFunction k v hk)).contDiff
    |>.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

theorem fullPairProfile_smooth (a b : InputCoeff) (c d : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fullPairProfile a b c d) :=
  (pairProfile_smooth a b).add ((show ContDiff ℝ n (damp hDamp) by unfold damp; fun_prop).mul
    ((contDiff_const.mul (direct_smooth _)).add (contDiff_const.mul (dual_smooth _ _ _))))

theorem fullPairProfile_hasDerivAt (a b : InputCoeff) (c d s : ℝ) :
    HasDerivAt (fullPairProfile a b c d) (deriv (fullPairProfile a b c d) s) s :=
  ((fullPairProfile_smooth a b c d (n := 1)).differentiable (by decide) s).hasDerivAt

theorem outAtom_integrable (S : SpectralMap) {k : ℝ} (hk : 0 < k)
    (h : k = HDamp ∨ k = hDamp) : Integrable (outAtom S k hk) := by
  have hc : Continuous (fun x : Point2 => (shellParameter x : ℂ)) := by
    unfold shellParameter
    fun_prop
  have ht := (differentiable_transformedFunction k hDamp hk).continuous.comp hc
  have ho : Continuous (outAtom S k hk) :=
    (show Continuous (fun x : Point2 => exp (-(Real.pi:ℂ)*hDamp*shellParameter x))
      by fun_prop).mul (S.continuous.comp ht)
  apply ((integrable_gaussian hDamp_pos).const_mul (‖S‖ * ‖lambdaFunction k hk‖)).mono'
    ho.aestronglyMeasurable
  filter_upwards [] with x
  rw [outAtom, norm_mul, Complex.norm_exp, mul_comm]
  have he : (-(Real.pi:ℂ) * hDamp * shellParameter x).re =
      -Real.pi * hDamp * shellParameter x := by simp
  rw [he]
  exact mul_le_mul_of_nonneg_right ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (transformedFunction_bound hk h (shellParameter_nonneg x)) (norm_nonneg _)))
      (Real.exp_pos _).le

theorem fourier_outAtom (S : SpectralMap) {k : ℝ} (hk : 0 < k)
    (h : k = HDamp ∨ k = hDamp) : 𝓕 (outAtom S k hk) = inAtom S k := by
  have hc : Continuous (fun x : Point2 => (shellParameter x : ℂ)) := by
    unfold shellParameter
    fun_prop
  have hi : Continuous (inAtom S k) :=
    (show Continuous (fun x : Point2 => exp (-(Real.pi:ℂ)*k*shellParameter x))
      by fun_prop).mul (S.continuous.comp (differentiable_phaseFunction.continuous.comp hc))
  have he : 𝓕 (inAtom S k) = outAtom S k hk := funext (fourier_spectral S hk hDamp)
  have hi' := hi.fourierInv_fourier_eq (integrable_spectral S hk)
    (by rw [he]; exact outAtom_integrable S hk h)
  rwa [he, Real.fourierInv_eq_fourier_comp_neg, show (fun x => outAtom S k hk (-x)) =
    outAtom S k hk by funext x; simp [outAtom, shellParameter]] at hi'

lemma cosine_add {f g : Point2 → ℝ} (hf : Integrable f) (hg : Integrable g)
    (u : Point2) :
    (∫ x, (f x + g x) * Real.cos (2 * Real.pi * inner ℝ u x)) =
    (∫ x, f x * Real.cos (2 * Real.pi * inner ℝ u x)) +
    (∫ x, g x * Real.cos (2 * Real.pi * inner ℝ u x)) := by
  have hm {a : Point2 → ℝ} (ha : Integrable a) :
      Integrable (fun x => a x * Real.cos (2 * Real.pi * inner ℝ u x)) :=
    ha.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun _ => Real.abs_cos_le_one _)
  simp only [add_mul]
  exact integral_add (hm hf) (hm hg)

lemma cosine_even {f : Point2 → ℂ} (hf : Integrable f) (he : ∀ x, f (-x) = f x)
    (u : Point2) : (𝓕 f u).re = ∫ x, (f x).re * Real.cos (2 * Real.pi * inner ℝ u x) := by
  have h : 𝓕⁻ f = 𝓕 f := by rw [Real.fourierInv_eq_fourier_comp_neg, funext he]
  have hh : 𝓕 f u + 𝓕⁻ f u =
      ∫ x, (Real.fourierChar (-inner ℝ x u)) • f x +
        (Real.fourierChar (-inner ℝ x (-u))) • f x := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Real.fourier_eq]
    exact (integral_add ((Real.fourierIntegral_convergent_iff u).mpr hf)
      ((Real.fourierIntegral_convergent_iff (-u)).mpr hf)).symm
  rw [h] at hh
  have hr := congrArg Complex.re hh
  rw [add_re] at hr
  have hi := (integral_re (((Real.fourierIntegral_convergent_iff u).mpr hf).add
    ((Real.fourierIntegral_convergent_iff (-u)).mpr hf))).symm
  have hx : (∫ x, ((Real.fourierChar (-inner ℝ x u)) • f x +
      (Real.fourierChar (-inner ℝ x (-u))) • f x).re) =
      2 * ∫ x, (f x).re * Real.cos (2 * Real.pi * inner ℝ u x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [inner_neg_right, neg_neg, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      Complex.mul_re, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      mul_neg, Real.cos_neg, Real.sin_neg, real_inner_comm x u]
    ring
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  exact hr.trans (hi.trans hx)

def atomPair (S T : SpectralMap) (k : ℝ) (hk : 0 < k) (x : Point2) :=
  (inAtom S k x).re + (outAtom T k hk x).re

theorem atomPair_integrable (S T : SpectralMap) {k : ℝ} (hk : 0 < k)
    (h : k = HDamp ∨ k = hDamp) : Integrable (atomPair S T k hk) :=
  (integrable_spectral S hk).re.add (outAtom_integrable T hk h).re

theorem atomPair_inversion (S T : SpectralMap) {k : ℝ} (hk : 0 < k)
    (h : k = HDamp ∨ k = hDamp) (u : Point2) :
    atomPair S T k hk u = ∫ x, atomPair T S k hk x * Real.cos (2 * Real.pi * inner ℝ u x) := by
  have ht : Integrable (inAtom T k) := integrable_spectral T hk
  have hs := outAtom_integrable S hk h
  unfold atomPair
  rw [cosine_add (f := fun x => (inAtom T k x).re) (g := fun x => (outAtom S k hk x).re) ht.re hs.re, ← cosine_even ht (by intro x; simp [inAtom, shellParameter]),
    ← cosine_even hs (by intro x; simp [outAtom, shellParameter]), fourier_outAtom S hk h,
    show 𝓕 (inAtom T k) = outAtom T k hk from funext (fourier_spectral T hk hDamp), add_comm]

theorem fullPairReal_integrable (a b : InputCoeff) (c d : ℝ) :
    Integrable (fullPairReal a b c d) :=
  (pairReal_integrable a b).add (atomPair_integrable ((c:ℂ) • spectralPCLM)
    ((d:ℂ) • spectralPCLM) hDamp_pos (Or.inr rfl))

theorem fullPairReal_cosine_inversion (a b : InputCoeff) (c d : ℝ) (u : Point2) :
    fullPairReal a b c d u =
      ∫ x, fullPairReal b a d c x * Real.cos (2 * Real.pi * inner ℝ u x) := by
  change pairReal a b u + atomPair ((c:ℂ) • spectralPCLM) ((d:ℂ) • spectralPCLM) _ hDamp_pos u =
    ∫ x, (pairReal b a x + atomPair ((d:ℂ) • spectralPCLM) ((c:ℂ) • spectralPCLM) _ hDamp_pos x) * _
  rw [cosine_add (pairReal_integrable b a) (atomPair_integrable _ _ hDamp_pos (Or.inr rfl)),
    pairReal_cosine_inversion, atomPair_inversion _ _ hDamp_pos (Or.inr rfl)]


/-! ## Physical profiles and moments -/
def cScale : ℝ := Real.pi / bGeom

theorem cScale_pos : 0 < cScale := div_pos Real.pi_pos bGeom_pos

def V_short_profile (p q s : ℝ) :=
  ∫ t in Ioi (1:ℝ), wTilde p q t * Real.exp (-cScale*s*t)

def W_short_profile (p q s : ℝ) :=
  ∫ t in Ioi (1:ℝ), wTilde p q t⁻¹ / t * Real.exp (-cScale*s*t)

theorem W_short_alpha (p q s : ℝ) : W_short_profile p q s =
    ∫ t in Ioo (0:ℝ) 1, wTilde p q t / t * Real.exp (-cScale*s/t) := by
  have hset : (fun α : ℝ => α⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (one_lt_inv₀ hu.1).mpr hu.2
    · intro ht
      exact ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩
  unfold W_short_profile
  rw [← hset, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun α hα => (hasDerivAt_inv hα.1.ne').hasDerivWithinAt) inv_injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro α hα
  simp only [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg α)),
    inv_inv, ← div_eq_mul_inv]
  field_simp [hα.1.ne']

theorem scale_shell (x : Point2) (t : ℝ) :
    -cScale * shellParameter x * t = -Real.pi * t * ‖x‖^2 := by
  change -(Real.pi / bGeom) * (bGeom * ‖x‖^2) * t = _
  field_simp [bGeom_pos.ne']

theorem W_short_eq_profile (p q : ℝ) (x : Point2) :
    W_short p q x = W_short_profile p q (shellParameter x) := by
  simp only [W_short, W_short_profile, scale_shell]

theorem V_short_eq_profile {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Point2) (hx : x ≠ 0) :
    ljPotential (ℓ * ‖x‖) - V_long (Real.pi^6/(120*ℓ^12)) (Real.pi^3/ℓ^6) x =
      V_short_profile (Real.pi^6/(120*ℓ^12)) (Real.pi^3/ℓ^6) (shellParameter x) := by
  rw [← lj_laplace_split hℓ (norm_pos_iff.mpr hx),
    show V_long (Real.pi^6/(120*ℓ^12)) (Real.pi^3/ℓ^6) x = Vlong ℓ ‖x‖ from
      setIntegral_congr_set Ioo_ae_eq_Ioc, add_sub_cancel_left]
  simp only [Vshort, V_short_profile, scale_shell, wTilde, laplaceWeight]

def moment (n : ℤ) (x : ℝ) := ∫ t in Ioi (1:ℝ), t ^ n * Real.exp (-x*t)

def scaledExpInt (n : ℕ) (x : ℝ) :=
  ∫ u in Ioi (0:ℝ), Real.exp (-x*u) / (1+u)^n

def vs : ℕ → ℝ → ℝ
  | 0, x => 1 / x
  | n+1, x => (1 + (n+1:ℕ) * vs n x) / x

lemma shift_Ioi (g : ℝ → ℝ) :
    (∫ u in Ioi (0:ℝ), g (1+u)) = ∫ t in Ioi (1:ℝ), g t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi (1:ℝ)).indicator g) 1]
  congr 1
  funext u
  simp [Set.indicator]

theorem moment_neg (n : ℕ) (x : ℝ) :
    moment (-(n:ℤ)) x = Real.exp (-x) * scaledExpInt n x := by
  rw [moment, scaledExpInt, ← integral_const_mul, ← shift_Ioi]
  congr 1
  funext u
  rw [mul_add, mul_one, Real.exp_add, zpow_neg, zpow_natCast]
  ring

theorem posMoment_int (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-x*t)) (Ioi 1) := by
  refine IntegrableOn.mono_set (t := Ioi (0:ℝ)) ?_ (Ioi_subset_Ioi zero_le_one)
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n:ℝ)) (p := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < (n:ℝ)) zero_lt_one hx)

theorem moment_integrable (n : ℤ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-x*t)) (Ioi 1) := by
  apply (posMoment_int n.toNat hx).mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  have hp := zero_lt_one.trans ht'
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_right (by simpa only [zpow_natCast] using zpow_le_zpow_right₀ ht'.le (Int.self_le_toNat n)) (Real.exp_pos _).le

theorem moment_nat (n : ℕ) {x : ℝ} (hx : 0 < x) :
    moment n x = Real.exp (-x) * vs n x := by
  induction n with
  | zero =>
    simp only [moment, Nat.cast_zero, zpow_zero, one_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos hx), vs]
    ring_nf
  | succ n ih =>
    have hlim : Tendsto (fun t : ℝ => t^(n+1) * Real.exp (-x*t)) atTop (𝓝 0) := by
      have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1)).comp
        (tendsto_const_nhds.pos_mul_atTop hx tendsto_id)).div_const (x^(n+1))
      rw [zero_div] at ht
      apply ht.congr
      intro t
      simp only [Function.comp_apply, id_eq, neg_mul, mul_pow]
      field_simp
    have h₁ := (posMoment_int n hx).const_mul ((n+1:ℕ):ℝ)
    have h₂ := (posMoment_int (n+1) hx).const_mul (-x)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 1)
      (fun t _ => ((((hasDerivAt_id' t).pow (n+1)).mul
        ((hasDerivAt_id' t).const_mul (-x)).exp).congr_deriv
        (show _ = (n+1:ℕ)*(t^n*Real.exp (-x*t)) + -x*(t^(n+1)*Real.exp (-x*t)) by
          simp only [Nat.add_sub_cancel, Pi.pow_apply]; ring))) (h₁.add h₂) hlim
    rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul] at h
    simp only [Pi.pow_apply, Pi.mul_apply, one_pow, one_mul, mul_one] at h
    simp only [moment, zpow_natCast] at ih ⊢
    rw [vs, ← mul_div_assoc, eq_div_iff hx.ne']
    linear_combination -h + ((n+1:ℕ):ℝ) * ih

theorem moment_hasDerivAt (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (moment n) (-moment (n+1) x) x := by
  unfold moment
  rw [← integral_neg]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1:ℝ)))
    (F := fun y t : ℝ => t ^ n * Real.exp (-y*t))
    (F' := fun y t : ℝ => -(t ^ (n+1) * Real.exp (-y*t)))
    (Ioi_mem_nhds (show x/2 < x by linarith))
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop))
    (moment_integrable n hx) (Measurable.aestronglyMeasurable (by fun_prop))
    (bound := fun t => t ^ (n+1) * Real.exp (-(x/2)*t))
  refine (h ?_ (moment_integrable _ (by positivity)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
    have hy' := mem_Ioi.mp hy
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y _
    have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
    refine ((((hasDerivAt_id' y).neg.mul_const t).exp).const_mul (t^n)).congr_deriv ?_
    rw [zpow_add₀ ht'.ne', zpow_one, Pi.neg_apply]
    ring

def physical (p q : ℝ) (i j : ℤ) (s : ℝ) :=
  p * moment i (cScale*s) - q * moment j (cScale*s)

theorem physical_int (p q : ℝ) (i j : ℤ) (s : ℝ)
    (hi : IntegrableOn (fun t : ℝ => t ^ i * Real.exp (-(cScale*s)*t)) (Ioi 1))
    (hj : IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-(cScale*s)*t)) (Ioi 1)) :
    physical p q i j s =
      ∫ t in Ioi (1:ℝ), (p * t ^ i - q * t ^ j) * Real.exp (-cScale*s*t) := by
  rw [physical, moment, moment, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi.const_mul _) (hj.const_mul _)]
  congr 1
  funext t
  simp only [neg_mul, sub_mul, mul_assoc]

theorem V_short_moments (p q : ℝ) {s : ℝ} (hs : 0 < s) :
    V_short_profile p q s = physical p q 5 2 s := by
  have h := mul_pos cScale_pos hs
  rw [physical_int p q _ _ s (moment_integrable _ h) (moment_integrable _ h)]
  simp [V_short_profile, wTilde]

theorem negativeMoment_int {n : ℤ} (hn : n < -1) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-x*t)) (Ioi 1) := by
  apply (integrableOn_Ioi_rpow_of_lt (by exact_mod_cast hn : (n:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_intCast]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ht'.le))

theorem W_short_moments (p q : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    W_short_profile p q s = physical p q (-6) (-3) s := by
  have h := mul_nonneg cScale_pos.le hs
  rw [physical_int p q _ _ s (negativeMoment_int (by decide) h)
    (negativeMoment_int (by decide) h)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
  norm_num [wTilde, zpow_neg]
  field_simp

def weightedMoment (v : ℝ) (n : ℤ) (s : ℝ) := weight v s * moment n (cScale*s)

theorem weightedMoment_hasDerivAt (v : ℝ) (n : ℤ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (weightedMoment v n)
      (Real.pi*v * weightedMoment v n s - cScale * weightedMoment v (n+1) s) s := by
  have h := (moment_hasDerivAt n (mul_pos cScale_pos hs)).comp s
    ((hasDerivAt_id' s).const_mul cScale)
  refine ((((hasDerivAt_id' s).const_mul (Real.pi*v)).exp).mul h).congr_deriv ?_
  simp only [weightedMoment, weight, Function.comp_apply]
  ring

theorem weightedMoment_deriv2 (v : ℝ) (n : ℤ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv (weightedMoment v n))
      ((Real.pi*v)^2 * weightedMoment v n s -
       2*(Real.pi*v)*cScale * weightedMoment v (n+1) s +
       cScale^2 * weightedMoment v (n+2) s) s := by
  have h := ((weightedMoment_hasDerivAt v n hs).const_mul (Real.pi*v)).sub
    ((weightedMoment_hasDerivAt v (n+1) hs).const_mul cScale)
  apply (h.congr_deriv (by rw [add_assoc n]; ring_nf)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with x hx using (weightedMoment_hasDerivAt v n hx).deriv

theorem weightedMoment_smooth (v : ℝ) (n : ℤ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 (weightedMoment v n) s := by
  have h (m : ℤ) : DifferentiableOn ℝ (weightedMoment v m) (Ioi 0) :=
    fun _ hx => (weightedMoment_hasDerivAt _ _ hx).differentiableAt.differentiableWithinAt
  have ht : ContDiffOn ℝ (1+1) (weightedMoment v n) (Ioi 0) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi, show (1:WithTop ℕ∞) = 0+1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi, contDiffOn_zero]
    refine ⟨h _, by simp, (fun _ hx => (weightedMoment_deriv2 v n hx).differentiableAt.differentiableWithinAt),
      by simp, ?_⟩
    exact ((((continuousOn_const.mul (h n).continuousOn).sub
      (continuousOn_const.mul (h (n+1)).continuousOn)).add
      (continuousOn_const.mul (h (n+2)).continuousOn))).congr
        (fun _ hx => (weightedMoment_deriv2 v n hx).deriv)
  exact ht.contDiffAt (Ioi_mem_nhds hs)

def target (p q : ℝ) (i j : ℤ) (v s : ℝ) :=
  p * weightedMoment v i s - q * weightedMoment v j s

theorem target_eq (p q : ℝ) (i j : ℤ) (v s : ℝ) :
    target p q i j v s = weight v s * physical p q i j s := by
  unfold target physical weightedMoment
  ring

theorem target_smooth (p q : ℝ) (i j : ℤ) (v : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 (target p q i j v) s :=
  (contDiffAt_const.mul (weightedMoment_smooth _ _ hs)).sub
    (contDiffAt_const.mul (weightedMoment_smooth _ _ hs))

theorem target_hasDerivAt (p q : ℝ) (i j : ℤ) (v : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (target p q i j v)
      (Real.pi*v*target p q i j v s - cScale*target p q (i+1) (j+1) v s) s := by
  refine (((weightedMoment_hasDerivAt v i hs).const_mul p).sub
    ((weightedMoment_hasDerivAt v j hs).const_mul q)).congr_deriv ?_
  unfold target
  ring

theorem target_deriv2 (p q : ℝ) (i j : ℤ) (v : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv (target p q i j v))
      ((Real.pi*v)^2 * target p q i j v s -
       2*(Real.pi*v)*cScale * target p q (i+1) (j+1) v s +
       cScale^2 * target p q (i+2) (j+2) v s) s := by
  have h := ((target_hasDerivAt p q i j v hs).const_mul (Real.pi*v)).sub
    ((target_hasDerivAt p q (i+1) (j+1) v hs).const_mul cScale)
  apply (h.congr_deriv (by rw [add_assoc i, add_assoc j]; ring_nf)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with x hx using (target_hasDerivAt p q i j v hx).deriv


/-! ## Hermite data. Each row is a real linear functional of two values. -/
def fIndex (i : Fin 10) (d : Fin 2) : Fin 21 := ⟨2*i.val+1+d.val, by omega⟩
def fSlot (j : Fin 21) : Fin 10 := ⟨(j.val-1)/2, by omega⟩
def fKind (j : Fin 21) : Fin 2 := ⟨(j.val-1)%2, by omega⟩
def residue (j : Fin 21) : ℤ := if j = 0 then 0 else finiteNodes (fSlot j)
def fNode (i : Fin 10) : Node :=
  ⟨finiteNodes i, (show ∀ i, 0 < (finiteNodes i:ℤ) by decide) i, finiteNode_mem i⟩

theorem residue_mem (j : Fin 21) : residue j ∈ mod36Residues := by revert j; decide

theorem index_data (i : Fin 10) (d : Fin 2) :
    fIndex i d ≠ 0 ∧ fSlot (fIndex i d) = i ∧ fKind (fIndex i d) = d ∧
    residue (fIndex i d) = (fNode i).val := by
  revert i d
  decide

def theta (n : Node) := Q (n.val%36)
def drift (n : Node) := D (n.val%36)
def radius (n : Node) : ℝ := n.val
theorem theta_pos (n : Node) : 0 < theta n := Q_pos n.property.2
theorem radius_one (n : Node) : 1 ≤ radius n := by
  unfold radius
  exact_mod_cast (show (1:ℤ) ≤ n.val from n.property.1)
theorem radius_pos (n : Node) : 0 < radius n := zero_lt_one.trans_le (radius_one n)

def hermite (n : Node) (d : Fin 2) (a b : ℝ) :=
  (if d = 0 then a else b - drift n * a) / theta n

def jet (n : Node) (d : Fin 2) (f : ℝ → ℝ) :=
  hermite n d (f (radius n)) (deriv f (radius n))

def transfer (S : SpectralMap) (k v : ℝ) (hk : 0 < k) (n : Node) (d : Fin 2) :=
  -jet n d (dual S k v hk)

def rowWave (k v : ℝ) (hk : 0 < k) (n : Node) (d : Fin 2) : Waves :=
  let f := transformedFunction k v hk (radius n)
  ((theta n:ℂ)⁻¹) • (if d = 0 then f else
    f * zetaFunction k v hk - (drift n : ℂ) • f)

theorem dual_deriv (S : SpectralMap) (k v : ℝ) (hk : 0 < k) (s : ℝ) :
    HasDerivAt (dual S k v hk) (S (transformedFunction k v hk s * zetaFunction k v hk)).re s :=
  (S.hasFDerivAt.comp_hasDerivAt (s:ℂ) (transformedFunction_hasDerivAt k v hk s)).real_of_complex

theorem transfer_eq (S : SpectralMap) (k v : ℝ) (hk : 0 < k) (n : Node) (d : Fin 2) :
    transfer S k v hk n d = -(S (rowWave k v hk n d)).re := by
  rw [transfer, jet, (dual_deriv _ _ _ _ _).deriv]
  simp only [rowWave, hermite, dual, map_smul, smul_eq_mul]
  split <;> simp only [map_sub, map_smul, smul_eq_mul, sub_re, ← ofReal_inv,
    re_ofReal_mul, div_eq_inv_mul]

def fWaves (j : Fin 21) :=
  if fKind j = 0 then cCoefficient (residue j) else dCoefficient (residue j)

def fColumn (j : Fin 21) : SpectralMap := atomSpectral (fWaves j)
def tColumn (i : TailCoord) : SpectralMap :=
  if i.2 = 0 then spectralCCLM i.1.val else spectralDCLM i.1.val

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fExtend (T : Fin 21 → E) : FiniteSpace →L[ℝ] E :=
  ∑ j : Fin 21, (PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 21 => ℝ) j).smulRight (T j)

theorem fExtend_apply (T : Fin 21 → E) (u : FiniteSpace) :
    fExtend T u = ∑ j : Fin 21, u j • T j := by
  simp [fExtend]

variable [CompleteSpace E]

theorem tExtend_sum {T : TailCoord → E} {M : ℝ} (hT : ∀ i, ‖T i‖ ≤ M)
    (w : TailSpace) : Summable (fun i => w i • T i) := by
  apply Summable.of_norm_bounded ((tailSpace_summable w).mul_right M)
  intro i
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hT _) (abs_nonneg _)

def tExtend (T : TailCoord → E) {M : ℝ} (hT : ∀ i, ‖T i‖ ≤ M) : TailSpace →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun w : TailSpace => ∑' i, w i • T i
      map_add' := by
        intro w t
        simp only [lp.coeFn_add, Pi.add_apply, add_smul,
          (tExtend_sum hT w).tsum_add (tExtend_sum hT t)]
      map_smul' := by
        intro r w
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, (tExtend_sum hT w).tsum_const_smul] }
    M (by
      intro w
      change ‖∑' i, w i • T i‖ ≤ _
      rw [tailSpace_norm, ← tsum_mul_left]
      have h (i : TailCoord) : ‖w i • T i‖ ≤ M * |w i| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hT _) (abs_nonneg _)
      have hs := (tailSpace_summable w).mul_left M
      have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg (w i • T i)) h hs
      exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum h hs))

end

def fSpec : FiniteSpace →L[ℝ] SpectralMap := fExtend fColumn

theorem fSpec_apply (u : FiniteSpace) :
    fSpec u = ∑ j : Fin 21, (u j : ℂ) • fColumn j := fExtend_apply fColumn u

theorem tColumn_norm (i : TailCoord) : ‖tColumn i‖ ≤ cVariation + dVariation := by
  have hc := (norm_nonneg (spectralCCLM i.1.val)).trans (spectralCCLM_norm i.1.val)
  have hd := (norm_nonneg (spectralDCLM i.1.val)).trans (spectralDCLM_norm i.1.val)
  unfold tColumn
  split
  · exact (spectralCCLM_norm _).trans (le_add_of_nonneg_right hd)
  · exact (spectralDCLM_norm _).trans (le_add_of_nonneg_left hc)

theorem complex_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : TailCoord → E) {M : ℝ} (hT : ∀ i, ‖T i‖ ≤ M) (w : TailSpace) :
    Summable (fun i => (w i:ℂ) • T i) := by
  apply Summable.of_norm_bounded ((tailSpace_summable w).mul_right M)
  intro i
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hT _) (abs_nonneg _)

theorem tSpec_sum (w : TailSpace) : Summable (fun i => (w i:ℂ) • tColumn i) :=
  complex_sum tColumn tColumn_norm w

def tSpec : TailSpace →L[ℝ] SpectralMap := tExtend tColumn tColumn_norm

theorem tSpec_apply (w : TailSpace) : tSpec w = ∑' i, (w i:ℂ) • tColumn i := rfl

def rawPair (a b : InputCoeff) (c d : ℝ) (x : Point2) :=
  atomPair (fSpec a.1) (fSpec b.1) HDamp HDamp_pos x +
  atomPair (tSpec a.2 + (c:ℂ) • spectralPCLM) (tSpec b.2 + (d:ℂ) • spectralPCLM)
    hDamp hDamp_pos x

theorem rawPair_integrable (a b : InputCoeff) (c d : ℝ) : Integrable (rawPair a b c d) :=
  (atomPair_integrable _ _ HDamp_pos (Or.inl rfl)).add
    (atomPair_integrable _ _ hDamp_pos (Or.inr rfl))

theorem rawPair_inversion (a b : InputCoeff) (c d : ℝ) (u : Point2) :
    rawPair a b c d u = ∫ x, rawPair b a d c x * Real.cos (2 * Real.pi * inner ℝ u x) := by
  unfold rawPair
  rw [cosine_add (atomPair_integrable _ _ HDamp_pos (Or.inl rfl))
    (atomPair_integrable _ _ hDamp_pos (Or.inr rfl)),
    atomPair_inversion _ _ HDamp_pos (Or.inl rfl) u, atomPair_inversion _ _ hDamp_pos (Or.inr rfl) u]

abbrev Blocks := BlockValues FiniteSpace TailSpace
def left (z : Blocks) : InputCoeff := (z.u1, z.w1)
def right (z : Blocks) : InputCoeff := (z.u2, z.w2)
def f_LJ (p q : ℝ) (z : Blocks) (x : Point2) :=
  V_long p q x + rawPair (left z) (right z) (-C_abs) C_abs x
def fhat_LJ (p q : ℝ) (z : Blocks) (x : Point2) :=
  W_short p q x + rawPair (right z) (left z) C_abs (-C_abs) x

theorem fhat_LJ_integrable (p q : ℝ) (z : Blocks) : Integrable (fhat_LJ p q z) :=
  (W_short_integrable p q).add (rawPair_integrable _ _ _ _)

theorem f_LJ_cosine_inversion (p q : ℝ) (z : Blocks) (u : Point2) :
    f_LJ p q z u = ∫ x, fhat_LJ p q z x * Real.cos (2 * Real.pi * inner ℝ u x) := by
  unfold f_LJ fhat_LJ
  rw [cosine_add (W_short_integrable p q) (rawPair_integrable _ _ _ _),
    laplace_split_cosine_inversion, rawPair_inversion _ _ _ _ u]

def fJet (j : Fin 21) (n : Node) (d : Fin 2) : ℝ :=
  if n.val%36 = residue j ∧ d = fKind j then 1 else 0

def tJet (i : TailCoord) (n : Node) (d : Fin 2) : ℝ :=
  if n.val = i.1.val.val ∧ d = i.2 then 1 else 0

def scalarJet (S : SpectralMap) (n : Node) (d : Fin 2) :=
  let f := phaseFunction (n.val:ℂ)
  if d = 0 then S f else S (f * frequencyFunction)

theorem scalarJet_eq (S : SpectralMap) (n : Node) :
    HasDerivAt (fun z => S (phaseFunction z)) (scalarJet S n 1) (n.val:ℂ) :=
  S.hasFDerivAt.comp_hasDerivAt _ (phaseFunction_hasDerivAt _)

theorem rawJet {S : SpectralMap} {A B : ℂ → ℂ} (n : Node) (k : Fin 2) (b : Prop)
    [Decidable b]
    (q r : ℝ) (he : b → q = theta n ∧ r = drift n)
    (h : ∀ z, S (phaseFunction z) = if k = 0 then
      (q:ℂ) * (A z + r * B z) else (q:ℂ) * B z)
    (ha : A n.val = if b then 1 else 0) (ha' : HasDerivAt A 0 (n.val:ℂ))
    (hb : B n.val = 0) (hb' : HasDerivAt B (if b then 1 else 0) (n.val:ℂ)) :
    scalarJet S n 0 = ((theta n * (if b ∧ (0:Fin 2) = k then 1 else 0) : ℝ):ℂ) ∧
    scalarJet S n 1 = ((theta n * ((if b ∧ (1:Fin 2) = k then 1 else 0) +
      drift n * (if b ∧ (0:Fin 2) = k then 1 else 0)) : ℝ):ℂ) := by
  constructor
  · change S (phaseFunction _) = _
    rw [h, ha, hb]
    fin_cases k <;> by_cases hx : b <;> simp [hx, show b → q = theta n from fun h => (he h).1]
  · have hd := scalarJet_eq S n
    rw [funext h] at hd
    fin_cases k
    · convert hd.unique ((ha'.add (hb'.const_mul (r:ℂ))).const_mul (q:ℂ)) using 1
      by_cases hx : b
      · simp [hx, (he hx).1, (he hx).2]
      · simp [hx]
    · convert hd.unique (hb'.const_mul (q:ℂ)) using 1
      by_cases hx : b
      · simp [hx, (he hx).1]
      · simp [hx]

def Matches (S : SpectralMap) (n : Node) (v : Fin 2 → ℝ) :=
  scalarJet S n 0 = ((theta n * v 0:ℝ):ℂ) ∧
  scalarJet S n 1 = ((theta n * (v 1 + drift n * v 0):ℝ):ℂ)

theorem fColumn_matches (j : Fin 21) (n : Node) :
    Matches (fColumn j) n (fJet j n) := by
  have hr := residue_mem j
  have he := Int.emod_eq_of_lt (residue_bounds hr).1 (residue_bounds hr).2
  have h := rawJet (S := fColumn j) (A := finiteC (residue j)) (B := finiteD (residue j))
    n (fKind j) (n.val%36 = residue j) (Q (residue j)) (D (residue j))
    (by intro e; simp [theta, drift, e]) (by
      intro z
      obtain ⟨ha,hb⟩ := raw_finite_columns _ hr z
      rw [fColumn, fWaves]
      split
      · rw [← ha, rawA_fourier _ hr, atomSpectral_apply]; rfl
      · rw [← hb, rawB_fourier _ hr, atomSpectral_apply]; rfl)
  by_cases h₀ : n.val%36 = residue j
  · obtain ⟨a,b,c,d⟩ := finite_jet (residue j) _ n.property.2 (h₀.trans he.symm)
    exact h (by rw [ite_eq_left h₀, a]) b c (by rw [ite_eq_left h₀]; exact d)
  · obtain ⟨a,b,c,d⟩ := finite_jet_other (residue j) _ n.property.2 (by rwa [he])
    exact h (by rw [ite_eq_right h₀, a]) b c (by rw [ite_eq_right h₀]; exact d)

theorem tColumn_matches (i : TailCoord) (n : Node) :
    Matches (tColumn i) n (tJet i n) := by
  have h := rawJet (S := tColumn i) (A := cBasis i.1) (B := dBasis i.1)
    n i.2 (n.val = i.1.val.val) (theta i.1.val) (drift i.1.val)
    (by intro e; simp [Subtype.ext e]) (by
      intro z
      obtain ⟨ha,hb⟩ := raw_tail_columns i.1 z
      rw [tColumn]
      split
      · rw [spectralCCLM_apply, spectralC_phase, ha]; rfl
      · rw [spectralDCLM_apply, spectralD_phase, hb]; rfl)
  by_cases h₀ : n.val = i.1.val.val
  · obtain ⟨a,b,c,d⟩ := tail_jet i.1
    exact h (by rw [ite_eq_left h₀, h₀, a]) (by rw [h₀]; exact b) (by rw [h₀, c])
      (by rw [ite_eq_left h₀, h₀]; exact d)
  · obtain ⟨a,b,c,d⟩ := tail_jet_other i.1 _ n.property.2 h₀
    exact h (by rw [ite_eq_right h₀, a]) b c (by rw [ite_eq_right h₀]; exact d)

def repeated (u : FiniteSpace) (n : Node) (d : Fin 2) :=
  ∑ j : Fin 21, u j * fJet j n d

theorem fSpec_matches (u : FiniteSpace) (n : Node) :
    Matches (fSpec u) n (repeated u n) := by
  have h (d : Fin 2) :
      scalarJet (fSpec u) n d = ∑ j, (u j:ℂ) * scalarJet (fColumn j) n d := by
    simp only [scalarJet, fSpec_apply, sum_apply, smul_apply, smul_eq_mul]
    split <;> rfl
  constructor
  · rw [h, repeated]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(fColumn_matches j n).1]
    push_cast
    ring
  · rw [h, repeated, repeated]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(fColumn_matches j n).2]
    push_cast
    ring

def atTail (w : TailSpace) (n : Node) (d : Fin 2) :=
  if hn : n.val ≥ 25 then w (⟨n,hn⟩,d) else 0

end LJMod36Operators
end
