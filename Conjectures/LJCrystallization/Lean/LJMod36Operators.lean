import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.LJCrystallization.Lean.LJBochnerKernel
import Conjectures.LJCrystallization.Lean.LJMod36AtomicCert
import Conjectures.LJCrystallization.Lean.LJ2DAnalyticBridgeAndUniqueness
import Conjectures.LJCrystallization.Lean.LJMod36Spectral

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

private lemma cosine_add {f g : Point2 → ℝ} (hf : Integrable f) (hg : Integrable g)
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

private lemma cosine_even {f : Point2 → ℂ} (hf : Integrable f) (he : ∀ x, f (-x) = f x)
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

private theorem scale_shell (x : Point2) (t : ℝ) :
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

private lemma shift_Ioi (g : ℝ → ℝ) :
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

private theorem posMoment_int (n : ℕ) {x : ℝ} (hx : 0 < x) :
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

private theorem physical_int (p q : ℝ) (i j : ℤ) (s : ℝ)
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

private theorem negativeMoment_int {n : ℤ} (hn : n < -1) {x : ℝ} (hx : 0 ≤ x) :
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

private theorem complex_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem rawJet {S : SpectralMap} {A B : ℂ → ℂ} (n : Node) (k : Fin 2) (b : Prop)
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

theorem tSpec_matches (w : TailSpace) (n : Node) :
    Matches (tSpec w) n (atTail w n) := by
  have h (d : Fin 2) :
      scalarJet (tSpec w) n d = ∑' i, (w i:ℂ) * scalarJet (tColumn i) n d := by
    unfold scalarJet
    dsimp only
    split <;> exact (ContinuousLinearMap.apply ℂ ℂ _).map_tsum (tSpec_sum w)
  have hzero (i : TailCoord) (hne : n.val ≠ i.1.val.val) :
      scalarJet (tColumn i) n 0 = 0 ∧ scalarJet (tColumn i) n 1 = 0 := by
    simpa [Matches, tJet, hne] using tColumn_matches i n
  unfold Matches
  rw [h, h]
  by_cases hn : n.val ≥ 25
  · let m : TailNode := ⟨n,hn⟩
    have aux (d : Fin 2) : (∑' i, (w i:ℂ) * scalarJet (tColumn i) n d) =
        ∑ i ∈ ({(m,0),(m,1)} : Finset TailCoord), (w i:ℂ) * scalarJet (tColumn i) n d := by
      apply tsum_eq_sum
      intro i hi
      have hne : n.val ≠ i.1.val.val := by
        intro he
        have he' : m = i.1 := Subtype.ext (Subtype.ext he)
        apply hi
        rcases i with ⟨k,d⟩
        fin_cases d <;> simp [he']
      rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
      · rw [(hzero i hne).1, mul_zero]
      · rw [(hzero i hne).2, mul_zero]
    rw [aux, aux]
    simp [(tColumn_matches _ n).1, (tColumn_matches _ n).2, tJet,
      atTail, hn, m]
    constructor <;> ring
  · have he (i : TailCoord) : n.val ≠ i.1.val.val := by
      have := i.1.property
      omega
    simp [fun i => (hzero i (he i)).1, fun i => (hzero i (he i)).2, atTail, hn]

theorem repeated_finite (u : FiniteSpace) (i : Fin 10) (d : Fin 2) :
    repeated u (fNode i) d = u (fIndex i d) := by
  have he : ∀ i d j, ((fNode i).val%36 = residue j ∧ d = fKind j) ↔ j = fIndex i d := by
    decide
  simp [repeated, fJet, he]

/-! ## Summing the repeated rows -/

abbrev Residue := ↥mod36Residues
def first (a : Residue) : ℤ := if a.val < 25 then a.val + 36 else a.val
def tailAddress (i : TailCoord) : (Residue × Fin 2) × ℕ :=
  ((⟨i.1.val.val%36, i.1.val.property.2⟩,i.2), ((i.1.val.val-25)/36).toNat)

theorem tailAddress_eq (i : TailCoord) :
    i.1.val.val = first (tailAddress i).1.1 + 36 * ((tailAddress i).2:ℤ) := by
  have := i.1.property
  unfold first tailAddress
  dsimp only
  split <;> omega

theorem tailAddress_inj : Function.Injective tailAddress := by
  intro i j h
  exact Prod.ext (Subtype.ext (Subtype.ext (by rw [tailAddress_eq i, h, ← tailAddress_eq j])))
    (congrArg (fun a => a.1.2) h)

def seriesCap (a : Residue → Fin 2 → ℝ) (r : ℝ) :=
  (∑ b : Residue, (a b 0 + a b 1)) / (1-r)

theorem period_sum_le (a : Residue → Fin 2 → ℝ) (ha : ∀ b d, 0 ≤ a b d) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (g : TailCoord → ℝ)
    (hg : ∀ i, g i ≤ a (tailAddress i).1.1 i.2 * r^(tailAddress i).2)
    (s : Finset TailCoord) : ∑ i ∈ s, g i ≤ seriesCap a r := by
  let f := fun i : (Residue × Fin 2) × ℕ => a i.1.1 i.1.2 * r^i.2
  have h0 (i) : 0 ≤ f i := mul_nonneg (ha _ _) (pow_nonneg hr _)
  have hsum : Summable f := (summable_prod_of_nonneg h0).mpr
    ⟨fun i => (summable_geometric_of_lt_one hr hr').mul_left (a i.1 i.2),
      (hasSum_fintype _).summable⟩
  calc
    _ ≤ ∑ i ∈ s, f (tailAddress i) := Finset.sum_le_sum (fun i _ => hg i)
    _ = ∑ i ∈ s.image tailAddress, f i := (Finset.sum_image tailAddress_inj.injOn).symm
    _ ≤ ∑' i, f i := hsum.sum_le_tsum _ (fun i _ => h0 i)
    _ = _ := by
      rw [hsum.tsum_prod, tsum_fintype, Fintype.sum_prod_type, seriesCap]
      simp only [f, tsum_mul_left, tsum_geometric_of_lt_one hr hr', Fin.sum_univ_two,
        ← Finset.sum_mul, div_eq_mul_inv]

def asTail (g : TailCoord → ℝ) {M : ℝ}
    (h : ∀ s : Finset TailCoord, ∑ i ∈ s, |g i| ≤ M) : TailSpace :=
  ⟨g, memℓp_gen (by simpa using summable_of_sum_le (fun i => abs_nonneg (g i)) h)⟩

theorem asTail_norm (g : TailCoord → ℝ) {M : ℝ}
    (h : ∀ s : Finset TailCoord, ∑ i ∈ s, |g i| ≤ M) : ‖asTail g h‖ ≤ M := by
  rw [tailSpace_norm]
  exact Real.tsum_le_of_sum_le (fun i => abs_nonneg (g i)) h

def eta := Real.pi * (HDamp - hDamp)
theorem eta_pos : 0 < eta := mul_pos Real.pi_pos (by norm_num [HDamp,hDamp])

def repRow (j : Fin 21) (i : TailCoord) :=
  Real.exp (-eta * radius i.1.val) * (fJet j i.1.val i.2 -
    if i.2 = 0 then 0 else eta * fJet j i.1.val 0)

def repCap := (1 + eta) / (Real.exp (36*eta) - 1)

theorem repRow_bound (j : Fin 21) (s : Finset TailCoord) :
    ∑ i ∈ s, |repRow j i| ≤ repCap := by
  let r := Real.exp (-eta * 36)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [eta_pos])
  let a (b : Residue) (d : Fin 2) := if b.val = residue j then
    (if d = fKind j then 1 else 0) + (if d = 1 ∧ fKind j = 0 then eta else 0) else 0
  have ha (b d) : 0 ≤ a b d := by
    unfold a
    have := eta_pos
    split_ifs <;> positivity
  have h (i : TailCoord) : |repRow j i| ≤ a (tailAddress i).1.1 i.2 * r * r^(tailAddress i).2 := by

    by_cases hb : (tailAddress i).1.1.val = residue j
    · have hfirst : 36 ≤ first (tailAddress i).1.1 := by
        have hres : ∀ j, residue j < 25 := by decide
        unfold first
        rw [hb, ite_eq_left (hres j)]
        have := (residue_bounds (residue_mem j)).1
        omega
      have h0 : (36:ℝ) + 36 * ((tailAddress i).2:ℝ) ≤ radius i.1.val := by
        unfold radius
        exact_mod_cast (show (36:ℤ) + 36 * ((tailAddress i).2:ℤ) ≤ i.1.val.val by
          linarith [tailAddress_eq i])
      have he : Real.exp (-eta * radius i.1.val) ≤ r * r^(tailAddress i).2 := by
        unfold r
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left h0 eta_pos.le]
      rw [repRow, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, mul_comm (a _ _)]
      refine mul_le_mul he ?_ (abs_nonneg _) (by positivity)
      change i.1.val.val%36 = residue j at hb
      have ht := eta_pos
      rcases (show i.2 = 0 ∨ i.2 = 1 by omega) with hd|hd <;>
        rcases (show fKind j = 0 ∨ fKind j = 1 by omega) with hk|hk <;>
        simp [a, tailAddress, fJet, hb, hd, hk, abs_of_pos ht]
    · have hn : i.1.val.val%36 ≠ residue j := hb
      simp [a, hb, repRow, fJet, hn]
  refine (period_sum_le (fun b d => a b d * r) (fun b d => mul_nonneg (ha b d) hr.le)
    hr.le hr' _ h s).trans ?_
  have he : ∀ b : Residue, (a b 0 * r + a b 1 * r) =
      if b = (⟨residue j,residue_mem j⟩ : Residue) then
        (if fKind j = 0 then (1+eta)*r else r) else 0 := by
    intro b
    rcases (show fKind j = 0 ∨ fKind j = 1 by omega) with hk|hk <;>
      by_cases hb : b.val = residue j <;> simp [a, hk, Subtype.ext_iff, hb]
    ring
  simp only [seriesCap, he, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hr2 : Real.exp (36*eta) = r⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [repCap, hr2, show r⁻¹ - 1 = (1-r)/r by field_simp, div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  split
  · exact le_rfl
  · nlinarith [eta_pos]

def A_op : FiniteSpace →L[ℝ] TailSpace :=
  fExtend (fun j => asTail (repRow j) (repRow_bound j))

theorem fExtend_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Fin 21 → E)
    {M : ℝ} (h : ∀ i, ‖T i‖ ≤ M) : ‖fExtend T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (T 0)).trans (h 0)) fun u => ?_
  rw [fExtend_apply, finiteSpace_norm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _)

theorem A_op_norm : ‖A_op‖ ≤ repCap := fExtend_norm _ fun _ => asTail_norm _ _

theorem A_op_apply (u : FiniteSpace) (i : TailCoord) :
    A_op u i = Real.exp (-eta * radius i.1.val) * (repeated u i.1.val i.2 -
      if i.2 = 0 then 0 else eta * repeated u i.1.val 0) := by
  simp only [A_op, fExtend_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  change ∑ j, u j * repRow j i = _
  unfold repRow repeated
  split
  · simp only [sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## The transformed wave envelope -/

def shift (k v X : ℝ) := v^2 + (4/3 - 2*k*v)*X
def rate (k v X : ℝ) := Real.pi * (k*X-v)
def Xmin := Xwave hDamp (5/6)
def speed (k v X : ℝ) := Real.pi * √(shift k v X)

theorem Xwave_pos {k : ℝ} (hk : 0 < k) (t : ℝ) : 0 < Xwave k t :=
  div_pos (by norm_num) (waveDen_pos hk t)

theorem lambda_norm {k : ℝ} (hk : 0 < k) (t : ℝ) :
    ‖lambda k t‖ = √(Xwave k t) := by
  have hd := waveDen_pos hk t
  have hb := bGeom_pos
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
  congr 1
  rw [lambda, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_apply]
  simp only [add_re, add_im, I_mul_re, I_mul_im, ofReal_im, ofReal_re, neg_zero,
    add_zero, zero_add, ← sq, mul_pow, bGeom_sq, Xwave]
  unfold waveDen at *
  field_simp

theorem zeta_norm {k : ℝ} (hk : 0 < k) (v t : ℝ) :
    ‖I * Real.pi * zeta k v t‖ = speed k v (Xwave k t) := by
  rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, speed]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
  congr 1
  have hx : (k^2+t^2)*Xwave k t = 4/3 := by
    have hd := waveDen_pos hk t
    exact mul_div_cancel₀ _ hd.ne'
  simp [zeta, Complex.normSq_apply, shift]
  linear_combination Xwave k t * hx

theorem transformed_norm {k : ℝ} (hk : 0 < k) (v t s : ℝ) :
    ‖transformedWave k v t s‖ =
      √(Xwave k t) * Real.exp (-rate k v (Xwave k t)*s) := by
  rw [transformedWave, norm_mul, lambda_norm hk, Complex.norm_exp]
  congr 2
  simp [zeta, rate]

theorem Xwave_anti {k : ℝ} (hk : 0 < k) {t u : ℝ} (htu : |t| ≤ u) :
    Xwave k u ≤ Xwave k t := by
  apply div_le_div_of_nonneg_left (by norm_num) (waveDen_pos hk _)
  unfold waveDen
  nlinarith [abs_le.mp htu |>.1, abs_le.mp htu |>.2]

theorem Xmin_bound : 3/2 < Real.pi*hDamp*Xmin := by
  norm_num [hDamp,Xmin,Xwave,waveDen]
  linarith [Real.pi_gt_three]

theorem rate_pos {k : ℝ} (hk : k = HDamp ∨ k = hDamp) {t : ℝ} (ht : |t| ≤ 5/6) :
    0 < rate k hDamp (Xwave k t) := by
  have hp : 0 < k := by rcases hk with rfl|rfl; exact HDamp_pos; exact hDamp_pos
  apply mul_pos Real.pi_pos
  apply sub_pos.mpr
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (Xwave_anti hp ht) hp.le)
  rcases hk with rfl|rfl <;> norm_num [Xwave, waveDen, HDamp, hDamp]

private theorem affine_exp {x y a b : ℝ} (hx : 0 < x) (hy : x ≤ y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : a+b*y ≤ (a+b*x) * Real.exp ((y-x)/x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hy ha]

private theorem sqrt_affine_exp {x y a b : ℝ} (hx : 0 < x) (hy : x ≤ y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : √(a+b*y) ≤ √(a+b*x) * Real.exp ((y-x)/x/2) := by
  refine (Real.sqrt_le_sqrt (affine_exp hx hy ha hb)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.exp_half]

def psi (k v a b s X : ℝ) :=
  (a + b * speed k v X) * √X * Real.exp (-rate k v X * s)

theorem psi_monotone {v a b s : ℝ} (hv : v = HDamp ∨ v = hDamp)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1 ≤ s) :
    AntitoneOn (psi hDamp v a b s) (Ici Xmin) := by
  intro x hx y _ hy
  have hx0 := (Xwave_pos hDamp_pos (5/6)).trans_le (mem_Ici.mp hx)
  have hc : 0 ≤ 4/3 - 2*hDamp*v := by rcases hv with rfl|rfl <;> norm_num [HDamp,hDamp]
  let u := (y-x)/x/2
  have hu : 0 ≤ u := by unfold u; exact div_nonneg (div_nonneg (sub_nonneg.mpr hy) hx0.le) (by norm_num)
  have he : √y ≤ √x * Real.exp u := by
    simpa [u] using sqrt_affine_exp hx0 hy (le_refl (0:ℝ)) (zero_le_one : (0:ℝ) ≤ 1)
  have hd : speed hDamp v y ≤ speed hDamp v x * Real.exp u := by
    unfold speed shift
    rw [mul_assoc Real.pi]
    exact mul_le_mul_of_nonneg_left (sqrt_affine_exp hx0 hy (sq_nonneg _) hc) Real.pi_pos.le
  have hg : a + b * speed hDamp v y ≤ (a + b * speed hDamp v x) * Real.exp u := by
    rw [add_mul, mul_assoc b]
    exact add_le_add (le_mul_of_one_le_right ha (Real.one_le_exp_iff.mpr hu))
      (mul_le_mul_of_nonneg_left hd hb)
  have hx1 : 1 ≤ Real.pi*hDamp*s*x := by
    have hp : 0 < Real.pi*hDamp := mul_pos Real.pi_pos hDamp_pos
    calc
      _ ≤ Real.pi*hDamp*Xmin := by linarith [Xmin_bound]
      _ ≤ Real.pi*hDamp*x := mul_le_mul_of_nonneg_left hx hp.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le hs) hx0.le]
  have hf : u + u + -rate hDamp v y * s ≤ -rate hDamp v x * s := by
    have hm : (y-x)/x ≤ Real.pi*hDamp*s*(y-x) := by
      rw [div_le_iff₀ hx0]
      nlinarith [mul_le_mul_of_nonneg_right hx1 (sub_nonneg.mpr hy)]
    unfold u rate
    linarith
  have hpos : 0 ≤ speed hDamp v x := by unfold speed; positivity
  unfold psi
  calc
    _ ≤ (a+b*speed hDamp v x)*Real.exp u * (√x*Real.exp u) *
        Real.exp (-rate hDamp v y*s) := by gcongr
    _ = (a+b*speed hDamp v x)*√x * Real.exp (u+u + -rate hDamp v y*s) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by gcongr

def envelope (k v : ℝ) (a : ℤ) (s : ℝ) (d : Fin 2) (t : ℝ) :=
  psi k v (if d = 0 then 1 else |D a|) (if d = 0 then 0 else 1) s (Xwave k t) / Q a

theorem envelope_nonneg (k v : ℝ) (a : ℤ) (ha : a ∈ mod36Residues) (s : ℝ)
    (d : Fin 2) (t : ℝ) : 0 ≤ envelope k v a s d t := by
  apply div_nonneg _ (Q_pos ha).le
  unfold psi speed
  split <;> positivity

theorem rowWave_bound (k v : ℝ) (hk : 0 < k) (n : Node) (d : Fin 2) (t : Spectrum) :
    ‖rowWave k v hk n d t‖ ≤ envelope k v (n.val%36) (radius n) d t.val := by
  simp only [rowWave, ContinuousMap.smul_apply, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (theta_pos n)]
  rw [envelope, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (theta_pos n).le)
  split
  · rw [transformedFunction_apply, transformed_norm hk]
    simp [psi]
  · simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, transformedFunction_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, transformed_norm hk]
    change _ * ‖I * Real.pi * zeta k v t.val‖ + _ ≤ _
    rw [zeta_norm hk]
    unfold psi drift
    exact le_of_eq (by ring)

theorem rowWave_band (v : ℝ) (hv : v = HDamp ∨ v = hDamp) (n : Node) (d : Fin 2)
    (t : Spectrum) {u : ℝ} (hu : u ≤ 5/6) (ht : |t.val| ≤ u) :
    ‖rowWave hDamp v hDamp_pos n d t‖ ≤ envelope hDamp v (n.val%36) (radius n) d u := by
  refine (rowWave_bound _ _ _ _ _ _).trans ?_
  apply div_le_div_of_nonneg_right _ (theta_pos n).le
  have h₁ : Xwave hDamp u ∈ Ici Xmin := Xwave_anti hDamp_pos
    (by rw [abs_of_nonneg ((abs_nonneg _).trans ht)]; exact hu)
  have h₂ := Xwave_anti hDamp_pos ht
  exact psi_monotone hv (by split <;> positivity) (by split <;> positivity)
    (radius_one n) h₁ ((mem_Ici.mp h₁).trans h₂) h₂

def tailEnvelope (k t : ℝ) :=
  seriesCap (fun a d => envelope k hDamp a (first a) d t)
    (Real.exp (-rate k hDamp (Xwave k t)*36))

theorem tailEnvelope_sum (k : ℝ) (hk : k = HDamp ∨ k = hDamp)
    {t : ℝ} (ht : |t| ≤ 5/6) (s : Finset TailCoord) :
    (∑ i ∈ s, envelope k hDamp (i.1.val.val%36) (radius i.1.val) i.2 t) ≤
      tailEnvelope k t := by
  refine period_sum_le _ (fun a d => envelope_nonneg _ _ _ a.property _ d _)
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith [rate_pos hk ht])) _ ?_ s
  intro i
  have he : radius i.1.val = (first (tailAddress i).1.1:ℝ) + 36 * ((tailAddress i).2:ℝ) := by
    unfold radius
    exact_mod_cast tailAddress_eq i
  unfold envelope psi
  rw [he, ← Real.exp_nat_mul, mul_add, Real.exp_add]
  change _ ≤ _ * Real.exp _
  simp only [tailAddress]
  exact le_of_eq (by ring_nf)

def finiteEnvelope (t : ℝ) :=
  ∑ j : Fin 21, if j = 0 then 0 else
    envelope hDamp HDamp ((fNode (fSlot j)).val%36) (radius (fNode (fSlot j))) (fKind j) t

def fRows (k : ℝ) (hk : 0 < k) (j : Fin 21) : Waves :=
  if j = 0 then 0 else rowWave k HDamp hk (fNode (fSlot j)) (fKind j)

theorem finiteEnvelope_sum (t : Spectrum) {u : ℝ} (hu : u ≤ 5/6) (ht : |t.val| ≤ u) :
    (∑ j : Fin 21, ‖fRows hDamp hDamp_pos j t‖) ≤ finiteEnvelope u := by
  apply Finset.sum_le_sum
  intro j _
  unfold fRows
  split
  · simp
  · exact rowWave_band _ (Or.inl rfl) _ _ t hu ht

/-! ## Discrete frequency bounds for the Paley-Wiener integrals -/

def band (j : ℕ) : ℝ := j / 18
def cut (l : Fin 31) (j : ℕ) := min |freq l| (band j)
def mass (l : Fin 31) (d : Fin 2) (j : ℕ) :=
  if d = 0 then Real.pi^2 * ((|freq l| - cut l j)^2 - (|freq l| - cut l (j+1))^2) / 2
  else Real.pi * (cut l (j+1) - cut l j)
def bandCap (d : Fin 2) (M : ℝ → ℝ) :=
  ∑ l : Fin 31, coeffAbs l * ∑ j ∈ Finset.range 15, mass l d j * M (band (j+1))
def atomCap (a : Fin 31 → ℂ) (M : ℝ → ℝ) := ∑ l, ‖a l‖ * M |freq l|

def Dominates (f : Waves) (M : ℝ → ℝ) :=
  ∀ (t : Spectrum) (u : ℝ), u ≤ 5/6 → |t.val| ≤ u → ‖f t‖ ≤ M u

private lemma cut_start (l : Fin 31) : cut l 0 = 0 := by
  simp [cut, band]

private lemma cut_end (l : Fin 31) : cut l 15 = |freq l| := by
  apply min_eq_left
  have := freq_mem l
  norm_num [band, abs_le]
  exact this

private lemma cut_mono (l : Fin 31) (j : ℕ) : cut l j ≤ cut l (j+1) := by
  unfold cut band
  gcongr
  omega

private lemma integral_band (l : Fin 31) (d : Fin 2) (f : ℝ → ℂ) (hf : Continuous f)
    (M : ℝ → ℝ)
    (h : ∀ t ∈ Icc 0 |freq l|, ∀ u : ℝ, u ≤ 5/6 → t ≤ u →
      ‖f t‖ ≤ (if d = 0 then Real.pi^2*(|freq l|-t) else Real.pi) * M u) :
    ‖∫ t in (0:ℝ)..|freq l|, f t‖ ≤
      ∑ j ∈ Finset.range 15, mass l d j * M (band (j+1)) := by
  have he := intervalIntegral.sum_integral_adjacent_intervals (n := 15) (a := cut l)
    (fun j _ => hf.intervalIntegrable (μ := volume) (cut l j) (cut l (j+1)))
  rw [cut_start, cut_end] at he
  rw [← he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' : (j:ℝ)+1 ≤ 15 := by exact_mod_cast Finset.mem_range.mp hj
  have ht : band (j+1) ≤ 5/6 := by unfold band; push_cast; linarith
  let b := band (j+1)
  calc
    _ ≤ ∫ t in cut l j..cut l (j+1),
        (if d = 0 then Real.pi^2*(|freq l|-t) else Real.pi)*M b := by
      apply intervalIntegral.norm_integral_le_of_norm_le (cut_mono l j)
      · refine ae_of_all _ fun t ht' => h t ⟨?_, ht'.2.trans (min_le_left _ _)⟩ b ht
          (ht'.2.trans (min_le_right _ _))
        exact le_trans (by unfold cut band; positivity) ht'.1.le
      · exact (show Continuous (fun t : ℝ =>
          (if d = 0 then Real.pi^2*(|freq l|-t) else Real.pi)*M b) by
          split <;> fun_prop).intervalIntegrable _ _
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, mass]
      split
      · rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (f := fun _ : ℝ => |freq l|) (g := fun x : ℝ => x) intervalIntegrable_const
            (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
        simp only [smul_eq_mul, b]
        ring
      · rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul, b]
        ring

private lemma integral_band_signed (l : Fin 31) (d : Fin 2) (f : ℝ → ℂ) (hf : Continuous f)
    (M : ℝ → ℝ)
    (h : ∀ t ∈ uIcc 0 (freq l), ∀ u : ℝ, u ≤ 5/6 → |t| ≤ u →
      ‖f t‖ ≤ (if d = 0 then Real.pi^2*|freq l-t| else Real.pi) * M u) :
    ‖∫ t in (0:ℝ)..freq l, f t‖ ≤
      ∑ j ∈ Finset.range 15, mass l d j * M (band (j+1)) := by
  rcases le_total 0 (freq l) with h0|h0
  · rw [← abs_of_nonneg h0] -- only the endpoint
    refine integral_band l d f hf M ?_
    intro t ht u hu htu
    rw [abs_of_nonneg h0] at ht
    simpa only [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
      h t (by rwa [uIcc_of_le h0]) u hu (by rwa [abs_of_nonneg ht.1])
  · have he : (∫ t in (0:ℝ)..|freq l|, f (-t)) = -(∫ t in (0:ℝ)..freq l, f t) := by
      rw [intervalIntegral.integral_comp_neg, abs_of_nonpos h0, neg_neg, neg_zero,
        intervalIntegral.integral_symm]
    rw [← norm_neg, ← he]
    refine integral_band l d _ (hf.comp continuous_neg) M ?_
    intro t ht u hu htu
    rw [abs_of_nonpos h0] at ht
    have he' : freq l ≤ -t := by linarith [ht.2]
    have he'' : |freq l - -t| = |freq l| - t := by
      rw [abs_of_nonpos (sub_nonpos.mpr he'), abs_of_nonpos h0]; ring
    simpa only [he'', Function.comp_apply] using h (-t) (by rw [uIcc_of_ge h0]; exact ⟨he',neg_nonpos.mpr ht.1⟩)
      u hu (by rwa [abs_neg, abs_of_nonneg ht.1])

theorem tColumn_bound (i : TailCoord) (f : Waves) (M : ℝ → ℝ) (h : Dominates f M) :
    ‖tColumn i f‖ ≤ bandCap i.2 M := by
  have h' (l : Fin 31) (t : ℝ) (ht : t ∈ uIcc 0 (freq l)) (u : ℝ) (hu : u ≤ 5/6)
      (htu : |t| ≤ u) : ‖LJMod36Spectral.extend f t‖ ≤ M u := by
    rw [extend_on _ _ (interval_frequency_subset l ht)]
    exact h _ _ hu htu
  unfold tColumn bandCap
  split
  next hd =>
    rw [spectralCCLM_apply, spectralC]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_mul, norm_exp_phase, mul_one, ← intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left
      (integral_band_signed l i.2 _ (by have := continuous_extend f; fun_prop) M ?_)
      (norm_nonneg _)
    intro t ht u hu htu
    rw [ite_eq_left hd, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, norm_mul, norm_mul, norm_exp_neg_phase, mul_one, ← ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (h' l t ht u hu htu) (by positivity)
  next hd =>
    rw [spectralDCLM_apply, spectralD]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_mul, norm_exp_phase, mul_one, ← intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left
      (integral_band_signed l i.2 _ (by have := continuous_extend f; fun_prop) M ?_)
      (norm_nonneg _)
    intro t ht u hu htu
    rw [ite_eq_right hd, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_mul, norm_exp_neg_phase, one_mul]
    exact mul_le_mul_of_nonneg_left (h' l t ht u hu htu) Real.pi_pos.le

theorem atom_bound (a : Fin 31 → ℂ) (f : Waves) (M : ℝ → ℝ)
    (h : ∀ t : Spectrum, ‖f t‖ ≤ M |t.val|) :
    ‖atomSpectral a f‖ ≤ atomCap a M := by
  rw [atomSpectral_apply, atomCap]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h ⟨_, freq_mem l⟩) (norm_nonneg _)

theorem spectralP_eq_atom : spectralPCLM = atomSpectral fourierCoeff := by
  ext f
  rw [spectralPCLM_apply, spectralP, atomSpectral_apply]

def finiteCap (M : ℝ → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 21 => atomCap (fWaves j) M)

def tailCap (M : ℝ → ℝ) := max (bandCap 0 M) (bandCap 1 M)

theorem fSpec_bound (u : FiniteSpace) (f : Waves) (M : ℝ → ℝ)
    (h : ∀ t : Spectrum, ‖f t‖ ≤ M |t.val|) : ‖fSpec u f‖ ≤ finiteCap M * ‖u‖ := by
  rw [fSpec_apply, sum_apply, finiteSpace_norm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((atom_bound (fWaves j) f M h).trans
    (Finset.le_sup' (fun j => atomCap (fWaves j) M) (Finset.mem_univ j))) (abs_nonneg _)

theorem tSpec_bound (w : TailSpace) (f : Waves) (M : ℝ → ℝ) (h : Dominates f M) :
    ‖tSpec w f‖ ≤ tailCap M * ‖w‖ := by
  have hs : Summable (fun i => (w i:ℂ) * tColumn i f) :=
    (tSpec_sum w).mapL (ContinuousLinearMap.apply ℂ ℂ f)
  have he : tSpec w f = ∑' i, (w i:ℂ) * tColumn i f :=
    (ContinuousLinearMap.apply ℂ ℂ f).map_tsum (tSpec_sum w)
  rw [he, tailSpace_norm, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun i => ?_) ((tailSpace_summable w).mul_left (tailCap M)))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ((tColumn_bound i f M h).trans ?_) (abs_nonneg _)
  rcases (show i.2 = 0 ∨ i.2 = 1 by omega) with h₀|h₀
  · rw [h₀]; exact le_max_left _ _
  · rw [h₀]; exact le_max_right _ _

private theorem signed_sum {ι : Type} (s : Finset ι) (f : ι → Waves) (S : SpectralMap) :
    ∃ g : Waves, (∀ t : Spectrum, ‖g t‖ ≤ ∑ i ∈ s, ‖f i t‖) ∧
      (∑ i ∈ s, |-(S (f i)).re|) ≤ ‖S g‖ := by
  let z (i : ι) : ℂ := if 0 ≤ (S (f i)).re then 1 else -1
  refine ⟨∑ i ∈ s, z i • f i, ?_, ?_⟩
  · intro t
    rw [ContinuousMap.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [ContinuousMap.smul_apply, norm_smul, z]
    split <;> simp
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [map_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, smul_eq_mul, abs_neg]
    unfold z
    split
    next h => simp [abs_of_nonneg h]
    next h => simp [abs_of_neg (lt_of_not_ge h)]

def C_cap := finiteCap (tailEnvelope HDamp)
def D_cap := tailCap (tailEnvelope hDamp)
def B_cap := tailCap finiteEnvelope
def K_cap := atomCap fourierCoeff (tailEnvelope hDamp)

def tRows (k : ℝ) (hk : 0 < k) (i : TailCoord) := rowWave k hDamp hk i.1.val i.2

theorem fRows_bound (w : TailSpace) :
    (∑ j, |-(tSpec w (fRows hDamp hDamp_pos j)).re|) ≤ B_cap * ‖w‖ := by
  obtain ⟨g,hg,h⟩ := signed_sum Finset.univ (fRows hDamp hDamp_pos) (tSpec w)
  exact h.trans (tSpec_bound w g _ fun t _ hu ht => (hg t).trans (finiteEnvelope_sum t hu ht))

theorem tRows_bound {k : ℝ} (hk : 0 < k) (h : k = HDamp ∨ k = hDamp)
    (s : Finset TailCoord) (t : Spectrum) :
    ∑ i ∈ s, ‖tRows k hk i t‖ ≤ tailEnvelope k |t.val| := by
  have ht : |t.val| ≤ 5/6 := abs_le.mpr t.property
  have he : Xwave k t.val = Xwave k |t.val| := by simp [Xwave,waveDen]
  refine le_trans (Finset.sum_le_sum fun i _ => rowWave_bound k hDamp hk i.1.val i.2 t) ?_
  simpa only [envelope, ← he] using tailEnvelope_sum k h (t := |t.val|) (by rwa [abs_abs]) s

theorem C_bound (u : FiniteSpace) (s : Finset TailCoord) :
    ∑ i ∈ s, |-(fSpec u (tRows HDamp HDamp_pos i)).re| ≤ C_cap * ‖u‖ := by
  obtain ⟨g,hg,h⟩ := signed_sum s (tRows HDamp HDamp_pos) (fSpec u)
  exact h.trans (fSpec_bound u g _ fun t =>
    (hg t).trans (tRows_bound HDamp_pos (Or.inl rfl) s t))

theorem D_bound (w : TailSpace) (s : Finset TailCoord) :
    ∑ i ∈ s, |-(tSpec w (tRows hDamp hDamp_pos i)).re| ≤ D_cap * ‖w‖ := by
  obtain ⟨g,hg,h⟩ := signed_sum s (tRows hDamp hDamp_pos) (tSpec w)
  refine h.trans (tSpec_bound w g _ fun t u hu ht => (hg t).trans ?_)
  refine le_trans (Finset.sum_le_sum fun i _ =>
    rowWave_band _ (Or.inr rfl) i.1.val i.2 t hu ht) ?_
  exact tailEnvelope_sum _ (Or.inr rfl) (by rwa [abs_of_nonneg ((abs_nonneg _).trans ht)]) s

theorem K_bound (s : Finset TailCoord) :
    ∑ i ∈ s, |-(spectralPCLM (tRows hDamp hDamp_pos i)).re| ≤ K_cap := by
  obtain ⟨g,hg,h⟩ := signed_sum s (tRows hDamp hDamp_pos) spectralPCLM
  rw [spectralP_eq_atom] at h ⊢
  exact h.trans (atom_bound _ g _ fun t =>
    (hg t).trans (tRows_bound hDamp_pos (Or.inr rfl) s t))

def K_TV : TailSpace :=
  asTail (fun i => -(spectralPCLM (tRows hDamp hDamp_pos i)).re) K_bound

theorem K_TV_norm : ‖K_TV‖ ≤ K_cap := asTail_norm _ K_bound

/-! ## Block maps -/

def evalRow (g : Waves) : SpectralMap →L[ℝ] ℝ :=
  (-Complex.reCLM).comp ((ContinuousLinearMap.apply ℂ ℂ g).restrictScalars ℝ)

def finiteMap (k : ℝ) (hk : 0 < k) : SpectralMap →L[ℝ] FiniteSpace :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 21 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => evalRow (fRows k hk j)))

theorem finiteMap_zero (k : ℝ) (hk : 0 < k) (S : SpectralMap) : finiteMap k hk S 0 = 0 := by
  change -(S (fRows k hk 0)).re = 0
  simp [fRows]

theorem finiteMap_row (k : ℝ) (hk : 0 < k) (S : SpectralMap) (i : Fin 10) (d : Fin 2) :
    finiteMap k hk S (fIndex i d) = transfer S k HDamp hk (fNode i) d := by
  change -(S (fRows k hk (fIndex i d))).re = _
  obtain ⟨h₁,h₂,h₃,_⟩ := index_data i d
  rw [fRows, ite_eq_right h₁, h₂, h₃, transfer_eq]

def origin (c : ℝ) : FiniteSpace := WithLp.toLp 1 (fun j => if j = 0 then c else 0)

def removeOrigin : FiniteSpace →L[ℝ] FiniteSpace :=
  1 - (PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 21 => ℝ) 0).smulRight (origin 1)

theorem removeOrigin_apply (u : FiniteSpace) : removeOrigin u = u - origin (u 0) := by
  change u - u 0 • origin 1 = _
  congr 1
  ext j
  simp [origin]

theorem removeOrigin_origin (c : ℝ) : removeOrigin (origin c) = 0 := by
  rw [removeOrigin_apply, show origin c 0 = c by rfl, sub_self]

def R_op := (finiteMap HDamp HDamp_pos).comp (fSpec.comp removeOrigin)
def B_op := (finiteMap hDamp hDamp_pos).comp tSpec
def R0 (c : ℝ) := finiteMap HDamp HDamp_pos (fSpec (origin C0Val)) +
  c • finiteMap hDamp hDamp_pos spectralPCLM

theorem R_op_origin (c : ℝ) : R_op (origin c) = 0 := by
  simp [R_op, removeOrigin_origin]

theorem R_op_zero (u : FiniteSpace) : R_op u 0 = 0 := finiteMap_zero _ _ _
theorem B_op_zero (w : TailSpace) : B_op w 0 = 0 := finiteMap_zero _ _ _

theorem B_op_norm : ‖B_op‖ ≤ B_cap := by
  have h : 0 ≤ B_cap := by
    let i : TailCoord := (⟨⟨25, by decide, by decide⟩, by decide⟩,0)
    have hi : Dominates 0 finiteEnvelope := by
      intro t u hu ht
      exact (show ‖(0:Waves) t‖ ≤ ∑ j, ‖fRows hDamp hDamp_pos j t‖ by
        simp; positivity).trans (finiteEnvelope_sum t hu ht)
    exact (norm_nonneg _).trans ((tColumn_bound i _ _ hi).trans (le_max_left _ _))
  refine ContinuousLinearMap.opNorm_le_bound _ h fun w => ?_
  rw [finiteSpace_norm]
  exact fRows_bound w

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tailMap (L : TailCoord → E →L[ℝ] ℝ) {M : ℝ}
    (h : ∀ (u : E) (s : Finset TailCoord), (∑ i ∈ s, |L i u|) ≤ M * ‖u‖) :
    E →L[ℝ] TailSpace :=
  LinearMap.mkContinuous
    { toFun := fun u => asTail (fun i => L i u) (h u)
      map_add' := by
        intro u v
        apply lp.ext
        funext i
        exact map_add (L i) u v
      map_smul' := by
        intro r u
        apply lp.ext
        funext i
        exact map_smul (L i) r u }
    M (fun u => asTail_norm _ (h u))

theorem tailMap_norm [Nontrivial E] (L : TailCoord → E →L[ℝ] ℝ) {M : ℝ}
    (h : ∀ (u : E) (s : Finset TailCoord), (∑ i ∈ s, |L i u|) ≤ M * ‖u‖) :
    ‖tailMap L h‖ ≤ M := by
  obtain ⟨u,hu⟩ := exists_ne (0:E)
  have he := (norm_nonneg _).trans (asTail_norm _ (h u))
  exact ContinuousLinearMap.opNorm_le_bound _ (nonneg_of_mul_nonneg_left he
    (norm_pos_iff.mpr hu)) fun v => asTail_norm _ (h v)
end

def C_op : FiniteSpace →L[ℝ] TailSpace :=
  tailMap (fun i => (evalRow (tRows HDamp HDamp_pos i)).comp fSpec) C_bound

def D_op : TailSpace →L[ℝ] TailSpace :=
  tailMap (fun i => (evalRow (tRows hDamp hDamp_pos i)).comp tSpec) D_bound

theorem C_op_norm : ‖C_op‖ ≤ C_cap := tailMap_norm (fun i => (evalRow (tRows HDamp HDamp_pos i)).comp fSpec) C_bound

theorem D_op_norm : ‖D_op‖ ≤ D_cap := by
  let i : TailCoord := (⟨⟨25, by decide, by decide⟩, by decide⟩,0)
  have : Nonempty TailCoord := ⟨i⟩
  have : Nontrivial TailSpace := by
    have h : (lp.single (E := fun _ : TailCoord => ℝ) 1 i 1 : TailSpace) ≠ 0 := by
      intro he
      have hh := congrArg (fun w : TailSpace => w i) he
      simp at hh
    exact ⟨_, _, h⟩
  exact tailMap_norm _ D_bound

theorem C_op_apply (u : FiniteSpace) (i : TailCoord) :
    C_op u i = transfer (fSpec u) HDamp hDamp HDamp_pos i.1.val i.2 :=
  (transfer_eq (fSpec u) HDamp hDamp HDamp_pos i.1.val i.2).symm

theorem D_op_apply (w : TailSpace) (i : TailCoord) :
    D_op w i = transfer (tSpec w) hDamp hDamp hDamp_pos i.1.val i.2 :=
  (transfer_eq (tSpec w) hDamp hDamp hDamp_pos i.1.val i.2).symm

theorem K_TV_apply (i : TailCoord) :
    K_TV i = transfer spectralPCLM hDamp hDamp hDamp_pos i.1.val i.2 :=
  (transfer_eq spectralPCLM hDamp hDamp hDamp_pos i.1.val i.2).symm

/-! ## A single positive density for both physical targets -/

def decay := cScale - Real.pi*hDamp
theorem decay_pos : 0 < decay := by
  have hb : bGeom < 1 := by nlinarith [bGeom_sq, bGeom_pos]
  rw [decay, sub_pos, cScale, lt_div_iff₀ bGeom_pos]
  nlinarith [mul_lt_mul_of_pos_left hb (mul_pos Real.pi_pos hDamp_pos),
    mul_lt_mul_of_pos_left (show hDamp < 1 by norm_num [hDamp]) Real.pi_pos]

def physicalCap (p q s : ℝ) := (|p| + |q|) * weightedMoment hDamp 7 s

theorem weightedMoment_pos (n : ℤ) (s : ℝ) : 0 ≤ weightedMoment hDamp n s := by
  refine mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi ?_)
  intro t ht
  have := zero_lt_one.trans (mem_Ioi.mp ht)
  positivity

theorem physicalCap_pos (p q s : ℝ) : 0 ≤ physicalCap p q s :=
  mul_nonneg (by positivity) (weightedMoment_pos _ _)

theorem weightedMoment_bound {n : ℤ} (hn : n ≤ 7) {s : ℝ} (hs : 0 < s) :
    weightedMoment hDamp n s ≤ weightedMoment hDamp 7 s := by
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hp := mul_pos cScale_pos hs
  refine setIntegral_mono_on (moment_integrable n hp) (moment_integrable 7 hp)
    measurableSet_Ioi (fun t ht => ?_)
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (mem_Ioi.mp ht).le hn)
    (Real.exp_pos _).le

theorem target_bound (p q : ℝ) {i j : ℤ} (hi : i ≤ 7) (hj : j ≤ 7)
    {s : ℝ} (hs : 0 < s) : |target p q i j hDamp s| ≤ physicalCap p q s := by
  unfold target physicalCap
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (weightedMoment_pos _ _),
    abs_of_nonneg (weightedMoment_pos _ _), add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (weightedMoment_bound hi hs) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (weightedMoment_bound hj hs) (abs_nonneg _))

theorem physicalCap_decay (p q : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    physicalCap p q (s+u) ≤ physicalCap p q s * Real.exp (-decay*u) := by
  unfold physicalCap weightedMoment
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold moment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
  refine setIntegral_mono_on ((moment_integrable 7
    (mul_pos cScale_pos (show 0 < s+u by linarith))).const_mul _)
    (((moment_integrable 7 (mul_pos cScale_pos hs)).const_mul _).mul_const _)
    measurableSet_Ioi (fun t ht => ?_)
  have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
  unfold weight decay
  rw [mul_left_comm, mul_left_comm (Real.exp _), mul_assoc (t^(7:ℤ)), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg cScale_pos.le hu) (sub_nonneg.mpr (mem_Ioi.mp ht).le)]

def physCurvature (p q s : ℝ) :=
  (Real.pi*hDamp + cScale)^2 * physicalCap p q s / 2

theorem target_curvature (p q : ℝ) {i j : ℤ} (hi : i ≤ 5) (hj : j ≤ 5)
    {s : ℝ} (hs : 0 < s) :
    CurvatureBound (target p q i j hDamp) (Ici s) (physCurvature p q s) := by
  refine ⟨fun t ht => target_smooth _ _ _ _ _ (hs.trans_le ht), ?_⟩
  intro t ht
  have ht' : s ≤ t := ht
  have h0 := hs.trans_le ht'
  have hm : physicalCap p q t ≤ physicalCap p q s := by
    have h := physicalCap_decay p q hs (sub_nonneg.mpr ht')
    rw [add_sub_cancel] at h
    exact h.trans (mul_le_of_le_one_right (physicalCap_pos _ _ _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr decay_pos.le)
        (sub_nonneg.mpr ht'))))
  rw [(target_deriv2 _ _ _ _ _ h0).deriv]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  have hc := cScale_pos
  have hh := hDamp_pos
  rw [abs_mul ((Real.pi*hDamp)^2), abs_mul (2*(Real.pi*hDamp)*cScale), abs_mul (cScale^2),
    abs_of_nonneg (sq_nonneg (Real.pi*hDamp)), abs_of_nonneg (sq_nonneg cScale),
    abs_of_pos (by positivity : 0 < 2*(Real.pi*hDamp)*cScale)]
  have h₀ := (target_bound p q (i := i) (j := j) (by omega) (by omega) h0).trans hm
  have h₁ := (target_bound p q (i := i+1) (j := j+1) (by omega) (by omega) h0).trans hm
  have h₂ := (target_bound p q (i := i+2) (j := j+2) (by omega) (by omega) h0).trans hm
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (by positivity))) (mul_le_mul_of_nonneg_left h₂
      (sq_nonneg _))).trans_eq (by unfold physCurvature; ring)

def physRowCap (p q : ℝ) (a : Residue) (d : Fin 2) :=
  ((if d = 0 then 1 else Real.pi*hDamp + cScale + |D a.val|) / Q a.val) *
    physicalCap p q (first a)

def Y_cap (p q : ℝ) := seriesCap (physRowCap p q) (Real.exp (-decay*36))

theorem physRow_bound (p q : ℝ) {i j : ℤ} (hi : i ≤ 5) (hj : j ≤ 5) (n : Node) (d : Fin 2) :
    |jet n d (target p q i j hDamp)| ≤
      ((if d = 0 then 1 else Real.pi*hDamp + cScale + |drift n|) / theta n) *
        physicalCap p q (radius n) := by
  have hs := radius_pos n
  have hh := hDamp_pos
  have hc := cScale_pos
  have h₀ := target_bound p q (i := i) (j := j) (by omega) (by omega) hs
  have h₁ := target_bound p q (i := i+1) (j := j+1) (by omega) (by omega) hs
  rw [jet, hermite, abs_div, abs_of_pos (theta_pos n), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (theta_pos n).le
  split
  · rwa [one_mul]
  rw [(target_hasDerivAt _ _ _ _ _ hs).deriv, add_mul, add_mul]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos hh)]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  · rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left h₁ hc.le
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)

set_option maxHeartbeats 550000 in
theorem Y_bound (p q : ℝ) {i j : ℤ} (hi : i ≤ 5) (hj : j ≤ 5) (s : Finset TailCoord) :
    ∑ m ∈ s, |jet m.1.val m.2 (target p q i j hDamp)| ≤ Y_cap p q := by
  have h₁ := hDamp_pos
  have hc := cScale_pos
  have h (a : Residue) (d : Fin 2) :
      0 ≤ (if d = 0 then 1 else Real.pi*hDamp + cScale + |D a.val|) / Q a.val :=
    div_nonneg (by split <;> positivity) (Q_pos a.property).le
  refine period_sum_le (physRowCap p q) (fun a d => mul_nonneg (h a d) (physicalCap_pos _ _ _))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith [decay_pos])) _ ?_ s
  intro m
  have hf : 0 < (first (tailAddress m).1.1 : ℝ) := by
    have hb := (residue_bounds (tailAddress m).1.1.property).1
    exact_mod_cast (show 0 < first (tailAddress m).1.1 by unfold first; split <;> omega)
  have he : radius m.1.val =
      (first (tailAddress m).1.1 : ℝ) + 36 * ((tailAddress m).2:ℝ) := by
    unfold radius
    exact_mod_cast tailAddress_eq m
  refine (physRow_bound p q hi hj _ _).trans ?_
  rw [he, physRowCap, mul_assoc, ← Real.exp_nat_mul, show ((tailAddress m).2:ℝ) *
    (-decay * 36) = -decay * (36 * ((tailAddress m).2:ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left (physicalCap_decay p q hf (by positivity)) (h (tailAddress m).1.1 m.2)

def Y1 (p q : ℝ) := asTail (fun m => jet m.1.val m.2 (target p q 5 2 hDamp))
  (Y_bound p q (by decide) (by decide))

def Y2 (p q : ℝ) := asTail (fun m => jet m.1.val m.2 (target p q (-6) (-3) hDamp))
  (Y_bound p q (by decide) (by decide))

def s1 (p q : ℝ) := Y1 p q + C_abs • K_TV
def s2 (p q : ℝ) := -Y2 p q - C_abs • K_TV

def finiteTarget (f : ℝ → ℝ) : FiniteSpace := WithLp.toLp 1 fun j =>
  if j = 0 then 0 else jet (fNode (fSlot j)) (fKind j) f

def r1 (p q : ℝ) := origin C0Val + R0 C_abs + finiteTarget (target p q 5 2 HDamp)
def r2 (p q : ℝ) := origin C0Val + R0 (-C_abs) - finiteTarget (target p q (-6) (-3) HDamp)

theorem targets_norm (p q : ℝ) (hy : 2*Y_cap p q ≤ YT_sum) (hk : K_cap ≤ KTV) :
    ‖s1 p q + s2 p q‖ ≤ YT_sum ∧
    ‖s1 p q - s2 p q‖ ≤ YT_sum + 2*C_abs*KTV := by
  have h₁ : ‖Y1 p q‖ ≤ Y_cap p q := asTail_norm _ _
  have h₂ : ‖Y2 p q‖ ≤ Y_cap p q := asTail_norm _ _
  have hK : ‖C_abs • K_TV‖ ≤ C_abs*KTV := by
    have hc : 0 ≤ C_abs := by norm_num [C_abs]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (K_TV_norm.trans hk) hc
  constructor
  · rw [show s1 p q + s2 p q = Y1 p q - Y2 p q by unfold s1 s2; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [show s1 p q - s2 p q = (Y1 p q + Y2 p q) + (C_abs • K_TV + C_abs • K_TV)
      by unfold s1 s2; abel]
    exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
      (by linarith))

/-! ## Analytic profiles of the coupled system -/

def scaledDirect (S : SpectralMap) (k v s : ℝ) :=
  weight (v-k) s * direct S s

def bare (a b : InputCoeff) (v s : ℝ) :=
  scaledDirect (fSpec a.1) HDamp v s + scaledDirect (tSpec a.2) hDamp v s +
  dual (fSpec b.1) HDamp v HDamp_pos s + dual (tSpec b.2) hDamp v hDamp_pos s

def side (a b : InputCoeff) (c v s : ℝ) :=
  bare a b v s + c * (dual spectralPCLM hDamp v hDamp_pos s - scaledDirect spectralPCLM hDamp v s)

def difference (a b : InputCoeff) (c : ℝ) (F : ℝ → ℝ → ℝ) (v s : ℝ) :=
  F v s - side a b c v s

def primal (p q : ℝ) := target p q 5 2
def dualTarget (p q v s : ℝ) := -target p q (-6) (-3) v s

def JR_exact (p q : ℝ) (z : Blocks) := difference (left z) (right z) C_abs (primal p q) hDamp
def JH_exact (p q : ℝ) (z : Blocks) (s : ℝ) :=
  -difference (right z) (left z) (-C_abs) (dualTarget p q) hDamp s

theorem weight_shift (v k s : ℝ) : weight (v-k) s = weight v s * damp k s := by
  unfold weight damp
  rw [← Real.exp_add]
  congr 1
  ring

theorem weight_cancel (v s : ℝ) : weight v s * damp v s = 1 := by
  rw [← weight_shift, sub_self]
  simp [weight]

theorem dual_shift (S : SpectralMap) (k v : ℝ) (hk : 0 < k) (s : ℝ) :
    dual S k v hk s = weight (v-hDamp) s * dual S k hDamp hk s := by
  have he : transformedFunction k v hk s =
      (weight (v-hDamp) s : ℂ) • transformedFunction k hDamp hk s := by
    apply ContinuousMap.ext
    intro t
    ·
      simp only [transformedFunction_apply, ContinuousMap.smul_apply, smul_eq_mul,
        transformedWave, weight, ofReal_exp]
      rw [mul_left_comm, ← Complex.exp_add]
      unfold zeta
      push_cast
      ring_nf
      simp only [I_sq]
      congr 2
      ring
  rw [dual, he, map_smul, smul_eq_mul, re_ofReal_mul]
  rfl

/-! ## Unscaled radial interface -/

def atomProfile (S T : SpectralMap) (k : ℝ) (hk : 0 < k) (s : ℝ) :=
  (exp (-(Real.pi:ℂ)*k*s) * S (phaseFunction s)).re +
  (exp (-(Real.pi:ℂ)*hDamp*s) * T (transformedFunction k hDamp hk s)).re

def rawPairProfile (a b : InputCoeff) (c d s : ℝ) :=
  atomProfile (fSpec a.1) (fSpec b.1) HDamp HDamp_pos s +
  atomProfile (tSpec a.2 + (c:ℂ) • spectralPCLM) (tSpec b.2 + (d:ℂ) • spectralPCLM)
    hDamp hDamp_pos s

theorem rawPair_eq_profile (a b : InputCoeff) (c d : ℝ) (x : Point2) :
    rawPair a b c d x = rawPairProfile a b c d (shellParameter x) := rfl

theorem rawPair_radial (a b : InputCoeff) (c d : ℝ) (x y : Point2) (h : ‖x‖ = ‖y‖) :
    rawPair a b c d x = rawPair a b c d y := by
  rw [rawPair_eq_profile, rawPair_eq_profile, show shellParameter x = shellParameter y by
    simp [shellParameter,h]]

theorem atomProfile_smooth (S T : SpectralMap) (k : ℝ) (hk : 0 < k) {n : WithTop ℕ∞} :
    ContDiff ℝ n (atomProfile S T k hk) := by
  have he : atomProfile S T k hk =
      fun s => damp k s * direct S s + damp hDamp s * dual T k hDamp hk s := by
    funext s
    simp only [atomProfile, direct, dual, damp, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp,
      re_ofReal_mul]
  rw [he]
  have hd (l : ℝ) : ContDiff ℝ n (damp l) := by unfold damp; fun_prop
  exact ((hd k).mul (direct_smooth _)).add ((hd _).mul (dual_smooth _ _ _))

theorem rawPairProfile_smooth (a b : InputCoeff) (c d : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rawPairProfile a b c d) :=
  (atomProfile_smooth _ _ _ _).add (atomProfile_smooth _ _ _ _)

theorem rawPairProfile_side (a b : InputCoeff) (c s : ℝ) :
    weight hDamp s * rawPairProfile a b (-c) c s = side a b c hDamp s := by
  simp only [side, bare, scaledDirect, weight_shift, direct, dual, rawPairProfile, atomProfile,
    add_apply, smul_apply, smul_eq_mul, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp,
    re_ofReal_mul, add_re, damp]
  have h := weight_cancel hDamp s
  unfold damp at h
  linear_combination ((fSpec b.1 (transformedFunction HDamp hDamp HDamp_pos s)).re +
    (tSpec b.2 (transformedFunction hDamp hDamp hDamp_pos s)).re +
    c*(spectralPCLM (transformedFunction hDamp hDamp hDamp_pos s)).re) * h

theorem rawPair_side (a b : InputCoeff) (c : ℝ) (x : Point2) :
    weight hDamp (shellParameter x) * rawPair a b (-c) c x =
      side a b c hDamp (shellParameter x) :=
  rawPairProfile_side a b c (shellParameter x)

theorem primal_slack {ℓ : ℝ} (hℓ : 0 < ℓ) (z : Blocks) {x : Point2} (hx : x ≠ 0) :
    let p := Real.pi^6/(120*ℓ^12)
    let q := Real.pi^3/ℓ^6
    JR_exact p q z (shellParameter x) =
      shellWeight (shellParameter x) * (ljPotential (ℓ*‖x‖) - f_LJ p q z x) := by
  have h : 0 < shellParameter x := mul_pos bGeom_pos (pow_pos (norm_pos_iff.mpr hx) _)
  dsimp only
  rw [JR_exact, difference, primal, target_eq, ← V_short_moments _ _ h,
    ← V_short_eq_profile hℓ x hx, ← rawPair_side, f_LJ, ← mul_sub, sub_sub]
  rfl

theorem dual_slack (p q : ℝ) (z : Blocks) (x : Point2) :
    JH_exact p q z (shellParameter x) = shellWeight (shellParameter x) * fhat_LJ p q z x := by
  rw [JH_exact, difference, dualTarget, target_eq, ← W_short_moments _ _ (shellParameter_nonneg x),
    ← W_short_eq_profile, ← rawPair_side, neg_neg, fhat_LJ]
  change _ = weight hDamp _ * _
  ring

theorem scaledDirect_smooth (S : SpectralMap) (k v : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (scaledDirect S k v) :=
  (show ContDiff ℝ n (weight (v-k)) by unfold weight; fun_prop).mul (direct_smooth S)

theorem bare_smooth (a b : InputCoeff) (v : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (bare a b v) :=
  (((scaledDirect_smooth _ _ _).add (scaledDirect_smooth _ _ _)).add
    (dual_smooth _ _ _)).add (dual_smooth _ _ _)

theorem side_smooth (a b : InputCoeff) (c v : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (side a b c v) :=
  (bare_smooth _ _ _).add (contDiff_const.mul ((dual_smooth _ _ _).sub
    (scaledDirect_smooth _ _ _)))

theorem direct_jet (S : SpectralMap) (n : Node) (y : Fin 2 → ℝ) (hm : Matches S n y)
    (d : Fin 2) (k v : ℝ) :
    jet n d (scaledDirect S k v) = weight (v-k) (radius n) *
      (y d + if d = 0 then 0 else Real.pi*(v-k)*y 0) := by
  have ha : direct S (radius n) = theta n * y 0 := by
    unfold direct radius
    rw [ofReal_intCast]
    exact congrArg Complex.re hm.1
  have hd : HasDerivAt (direct S) (theta n * (y 1 + drift n * y 0)) (radius n) := by
    have h := scalarJet_eq S n
    rw [hm.2, ← Complex.ofReal_intCast] at h
    exact h.real_of_complex
  have hw := (((hasDerivAt_id' (radius n)).const_mul (Real.pi*(v-k))).exp).mul hd
  have hw' : HasDerivAt (scaledDirect S k v) _ (radius n) := hw
  rw [jet, hw'.deriv, scaledDirect, ha]
  unfold hermite weight
  have ht := theta_pos n
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> norm_num <;> field_simp
  ring

theorem P_matches (n : Node) : Matches spectralPCLM n (fun _ => 0) := by
  constructor
  · change spectralPCLM (phaseFunction n.val) = _
    simp [spectralPCLM_apply, spectralP_phase, P_node]
  · have h := scalarJet_eq spectralPCLM n
    simp only [spectralPCLM_apply, spectralP_phase] at h
    simpa using h.unique (double_zero n.property.2).2

theorem direct_P (s : ℝ) : direct spectralPCLM s = sineProduct s := by
  simp [direct, spectralPCLM_apply, spectralP_phase, P_complex_ofReal]

theorem jet_add (n : Node) (d : Fin 2) {f g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (radius n)) (hg : DifferentiableAt ℝ g (radius n)) :
    jet n d (fun s => f s + g s) = jet n d f + jet n d g := by
  simp only [jet, deriv_fun_add hf hg, hermite]
  split <;> ring

theorem jet_sub (n : Node) (d : Fin 2) {f g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (radius n)) (hg : DifferentiableAt ℝ g (radius n)) :
    jet n d (fun s => f s - g s) = jet n d f - jet n d g := by
  simp only [jet, deriv_fun_sub hf hg, hermite]
  split <;> ring

theorem jet_const_mul (n : Node) (d : Fin 2) (c : ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (radius n)) :
    jet n d (fun s => c * f s) = c * jet n d f := by
  simp only [jet, (hf.hasDerivAt.const_mul c).deriv, hermite]
  split <;> ring

theorem jet_neg (n : Node) (d : Fin 2) {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (radius n)) :
    jet n d (fun s => -f s) = -jet n d f := by
  have hn : HasDerivAt (fun s => -f s) _ (radius n) := hf.hasDerivAt.neg
  simp only [jet, hn.deriv, hermite]
  split <;> ring

theorem side_jet (n : Node) (d : Fin 2) (a b : InputCoeff) (c v : ℝ) :
    jet n d (side a b c v) =
      jet n d (scaledDirect (fSpec a.1) HDamp v) + jet n d (scaledDirect (tSpec a.2) hDamp v) -
      transfer (fSpec b.1) HDamp v HDamp_pos n d - transfer (tSpec b.2) hDamp v hDamp_pos n d -
      c * transfer spectralPCLM hDamp v hDamp_pos n d := by
  have h₁ := (scaledDirect_smooth (fSpec a.1) HDamp v (n := 1)).differentiable (by decide) (radius n)
  have h₂ := (scaledDirect_smooth (tSpec a.2) hDamp v (n := 1)).differentiable (by decide) (radius n)
  have h₃ := (dual_deriv (fSpec b.1) HDamp v HDamp_pos (radius n)).differentiableAt
  have h₄ := (dual_deriv (tSpec b.2) hDamp v hDamp_pos (radius n)).differentiableAt
  have h₅ := (dual_deriv spectralPCLM hDamp v hDamp_pos (radius n)).differentiableAt
  have h₆ := (scaledDirect_smooth spectralPCLM hDamp v (n := 1)).differentiable (by decide) (radius n)
  have h₇ := (bare_smooth a b v (n := 1)).differentiable (by decide) (radius n)
  unfold side
  rw [jet_add _ _ h₇ ((h₅.fun_sub h₆).const_mul c), jet_const_mul _ _ _ (h₅.fun_sub h₆),
    jet_sub _ _ h₅ h₆, direct_jet _ _ _ (P_matches n)]
  unfold bare
  rw [jet_add _ _ (((h₁.fun_add h₂).fun_add h₃)) h₄, jet_add _ _ (h₁.fun_add h₂) h₃, jet_add _ _ h₁ h₂]
  simp only [transfer, mul_zero, ite_self, add_zero]
  ring

theorem jet_zero (n : Node) {f : ℝ → ℝ}
    (h : ∀ d, jet n d f = 0) : f (radius n) = 0 ∧ deriv f (radius n) = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  simp [jet,hermite,div_eq_zero_iff,(theta_pos n).ne'] at h₀
  simp [jet,hermite,div_eq_zero_iff,(theta_pos n).ne',h₀] at h₁
  exact ⟨h₀,h₁⟩

theorem side_shift (a b : InputCoeff) (c v s : ℝ) :
    side a b c v s = weight (v-hDamp) s * side a b c hDamp s := by
  have he (k : ℝ) : weight (v-k) s = weight (v-hDamp) s * weight (hDamp-k) s := by
    unfold weight
    rw [← Real.exp_add]
    congr 1
    ring
  unfold side bare scaledDirect
  rw [dual_shift _ HDamp v, dual_shift _ hDamp v, dual_shift spectralPCLM hDamp v,
    he HDamp, sub_self, show weight 0 s = 1 by simp [weight]]
  ring

theorem zero_of_weighted {g f : ℝ → ℝ} {v s : ℝ} (hf : DifferentiableAt ℝ f s)
    (he : ∀ t, g t = weight v t * f t)
    (h : g s = 0 ∧ deriv g s = 0) : f s = 0 ∧ deriv f s = 0 := by
  have hn : weight v s ≠ 0 := (Real.exp_pos _).ne'
  have hz := (mul_eq_zero.mp ((he s).symm.trans h.1)).resolve_left hn
  have hd : HasDerivAt (weight v) _ s :=
    ((hasDerivAt_id' s).const_mul (Real.pi*v)).exp
  have he' := h.2
  rw [funext he, deriv_fun_mul hd.differentiableAt hf, hz, mul_zero, zero_add] at he'
  exact ⟨hz, (mul_eq_zero.mp he').resolve_left hn⟩

def finiteRhs (c : ℝ) (F : ℝ → ℝ → ℝ) :=
  origin C0Val + R0 c + finiteTarget (F HDamp)

def FiniteEquation (a b : InputCoeff) (c : ℝ) (F : ℝ → ℝ → ℝ) :=
  a.1 = R_op b.1 + B_op b.2 + finiteRhs c F

def TailEquation (a b : InputCoeff) (c : ℝ) (F : ℝ → ℝ → ℝ) :=
  ∀ m : TailCoord, a.2 m = C_op b.1 m + D_op b.2 m - A_op a.1 m +
    (jet m.1.val m.2 (F hDamp) + c * K_TV m)

def RegularTarget (F : ℝ → ℝ → ℝ) :=
  (∀ v s, 0 < s → DifferentiableAt ℝ (F v) s) ∧
  ∀ v s, F v s = weight (v-hDamp) s * F hDamp s

theorem primal_regular (p q : ℝ) : RegularTarget (primal p q) := by
  refine ⟨fun _ _ hs => (target_hasDerivAt _ _ _ _ _ hs).differentiableAt, ?_⟩
  intro v s
  rw [primal, target_eq, target_eq, weight_shift]
  linear_combination -(weight v s * physical p q 5 2 s) * weight_cancel hDamp s

theorem dual_regular (p q : ℝ) : RegularTarget (dualTarget p q) := by
  refine ⟨fun _ _ hs => (target_hasDerivAt _ _ _ _ _ hs).differentiableAt.neg, ?_⟩
  intro v s
  simp only [dualTarget, target_eq, weight_shift]
  linear_combination (weight v s * physical p q (-6) (-3) s) * weight_cancel hDamp s

theorem finiteOrigin {a b : InputCoeff} {c : ℝ} {F : ℝ → ℝ → ℝ}
    (h : FiniteEquation a b c F) : a.1 0 = C0Val := by
  unfold FiniteEquation at h
  rw [h]
  simp [finiteRhs, R0, finiteTarget, origin, R_op_zero, B_op_zero, finiteMap_zero]

theorem finiteHermite {a b : InputCoeff} {c : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : RegularTarget F) (h : FiniteEquation a b c F) (hb : b.1 0 = C0Val)
    (i : Fin 10) :
    difference a b c F hDamp (radius (fNode i)) = 0 ∧
      deriv (difference a b c F hDamp) (radius (fNode i)) = 0 := by
  let n := fNode i
  have hdiff (v : ℝ) := (hF.1 v _ (radius_pos n)).fun_sub
    ((side_smooth a b c v (n := 1)).differentiable (by decide) (radius n))
  apply zero_of_weighted (v := HDamp-hDamp) (g := difference a b c F HDamp) (hdiff _)
  · intro t
    rw [difference, hF.2, side_shift, mul_sub]
  apply jet_zero
  intro d
  have he : a.1 = finiteMap HDamp HDamp_pos (fSpec b.1) + B_op b.2 +
      (origin C0Val + c • finiteMap hDamp hDamp_pos spectralPCLM + finiteTarget (F HDamp)) := by
    unfold FiniteEquation at h
    rw [h, R_op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      removeOrigin_apply, hb, map_sub, map_sub, finiteRhs, R0]
    abel
  have he' := congrArg (fun u : FiniteSpace => u (fIndex i d)) he
  have h₀ := (index_data i d).1
  have ho : origin C0Val (fIndex i d) = 0 := by simp [origin, h₀]
  have ht : finiteTarget (F HDamp) (fIndex i d) = jet (fNode i) d (F HDamp) := by
    simp [finiteTarget, h₀, (index_data i d).2.1, (index_data i d).2.2.1]
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ho, ht, B_op, ContinuousLinearMap.comp_apply, finiteMap_row, zero_add] at he'
  have hn : ¬(fNode i).val ≥ 25 := (show ∀ i, ¬(fNode i).val ≥ 25 by decide) i
  unfold difference
  rw [jet_sub _ _ (hF.1 _ _ (radius_pos _))
    ((side_smooth _ _ _ _ (n := 1)).differentiable (by decide) _),
    side_jet, direct_jet _ _ _ (fSpec_matches _ _), direct_jet _ _ _ (tSpec_matches _ _)]
  simp only [n, atTail, dite_eq_right hn, repeated_finite, sub_self, mul_zero, zero_mul, ite_self,
    add_zero, show weight 0 (radius (fNode i)) = 1 by simp [weight], one_mul]
  linear_combination -he'

theorem tailHermite {a b : InputCoeff} {c : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : RegularTarget F) (h : TailEquation a b c F) (n : TailNode) :
    difference a b c F hDamp (radius n.val) = 0 ∧
      deriv (difference a b c F hDamp) (radius n.val) = 0 := by
  apply jet_zero
  intro d
  have he := h (n,d)
  rw [A_op_apply, C_op_apply, D_op_apply, K_TV_apply] at he
  dsimp only at he
  unfold difference
  rw [jet_sub _ _ (hF.1 _ _ (radius_pos _))
    ((side_smooth _ _ _ _ (n := 1)).differentiable (by decide) _),
    side_jet, direct_jet _ _ _ (fSpec_matches _ _), direct_jet _ _ _ (tSpec_matches _ _)]
  have he' : Real.pi * (hDamp - HDamp) = -eta := by unfold eta; ring
  simp only [atTail, dite_eq_left n.property, sub_self, zero_mul, mul_zero, ite_self, add_zero,
    Real.exp_zero, one_mul, weight, he']
  split_ifs at * <;> linear_combination -he

theorem allHermite {a b : InputCoeff} {c : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : RegularTarget F) (h : FiniteEquation a b c F) (hb : b.1 0 = C0Val)
    (ht : TailEquation a b c F) (n : Node) :
    difference a b c F hDamp (radius n) = 0 ∧
      deriv (difference a b c F hDamp) (radius n) = 0 := by
  by_cases hn : n.val ≥ 25
  · exact tailHermite hF ht ⟨n,hn⟩
  · obtain ⟨i,hi⟩ := not_not.mp (mt (tail_iff_not_finite n).mpr hn)
    rw [show n = fNode i from Subtype.ext hi.symm]
    exact finiteHermite hF h hb i

def Solves (p q : ℝ) (z : Blocks) :=
  CoupledSystem R_op B_op C_op A_op D_op (r1 p q) (r2 p q) (s1 p q) (s2 p q) z

theorem r2_eq (p q : ℝ) : r2 p q = finiteRhs (-C_abs) (dualTarget p q) := by
  have h : finiteTarget (dualTarget p q HDamp) = -finiteTarget (target p q (-6) (-3) HDamp) := by
    ext j
    simp only [finiteTarget, WithLp.ofLp_toLp, WithLp.ofLp_neg, Pi.neg_apply]
    split
    · simp
    · exact jet_neg _ _ (target_hasDerivAt _ _ _ _ _ (radius_pos _)).differentiableAt
  rw [r2, finiteRhs, h, sub_eq_add_neg]

theorem Solves.finite {p q : ℝ} {z : Blocks} (h : Solves p q z) :
    FiniteEquation (left z) (right z) C_abs (primal p q) ∧
    FiniteEquation (right z) (left z) (-C_abs) (dualTarget p q) := by
  refine ⟨h.1, ?_⟩
  have ht := h.2.1
  rw [r2_eq] at ht
  exact ht

theorem Solves.origin {p q : ℝ} {z : Blocks} (h : Solves p q z) :
    z.u1 0 = C0Val ∧ z.u2 0 = C0Val :=
  ⟨finiteOrigin h.finite.1,finiteOrigin h.finite.2⟩

theorem exact_primal_hermite_nodes {p q : ℝ} {z : Blocks} (h : Solves p q z) (m : Node) :
    JR_exact p q z m.val = 0 ∧ deriv (JR_exact p q z) m.val = 0 := by
  refine allHermite (primal_regular p q) h.finite.1 h.origin.2 ?_ m
  intro i
  have hh := congrArg (fun w : TailSpace => w i) h.2.2.1
  exact hh

theorem exact_dual_hermite_nodes {p q : ℝ} {z : Blocks} (h : Solves p q z) (m : Node) :
    JH_exact p q z m.val = 0 ∧ deriv (JH_exact p q z) m.val = 0 := by
  have ht : TailEquation (right z) (left z) (-C_abs) (dualTarget p q) := by
    intro i
    have hh := congrArg (fun w : TailSpace => w i) h.2.2.2
    refine hh.trans (congrArg (C_op z.u1 i + D_op z.w1 i - A_op z.u2 i + ·) ?_)
    change (-jet i.1.val i.2 (target p q (-6) (-3) hDamp) - C_abs*K_TV i) =
      (jet _ _ (fun s => -target p q (-6) (-3) hDamp s) + _)
    rw [jet_neg _ _ (target_hasDerivAt _ _ _ _ _ (radius_pos _)).differentiableAt, neg_mul,
      ← sub_eq_add_neg]
  obtain ⟨hv,hd⟩ := allHermite (dual_regular p q) h.finite.2 h.origin.1 ht m
  change (-difference _ _ _ _ _ (radius m)) = 0 ∧ deriv (-difference _ _ _ _ _) (radius m) = 0
  rw [deriv.neg, hv, hd, neg_zero]
  exact ⟨rfl,rfl⟩

/-! ## Second derivatives of the spectral columns -/

def phaseRate (k : ℝ) : Waves :=
  ⟨fun t => (Real.pi*(hDamp-k):ℝ) + I * Real.pi * t.val, by fun_prop⟩

def phaseWave (k : ℝ) (s : ℂ) := NormedSpace.exp (s • phaseRate k)

theorem phaseWave_apply (k : ℝ) (s : ℂ) (t : Spectrum) :
    phaseWave k s t = exp (s * phaseRate k t) :=
  exponential_apply (s • phaseRate k) t

theorem scaledDirect_eq (S : SpectralMap) (k : ℝ) :
    scaledDirect S k hDamp = fun s : ℝ => (S (phaseWave k s)).re := by
  funext s
  have he : phaseWave k s = (weight (hDamp-k) s:ℂ) • phaseFunction s := by
    apply ContinuousMap.ext
    intro t
    rw [phaseWave_apply]
    change exp _ = (weight _ _:ℂ) * exp _
    rw [weight, ofReal_exp, ← Complex.exp_add]
    congr 1
    change (s:ℂ) * (((Real.pi*(hDamp-k):ℝ):ℂ) + I * Real.pi * t.val) = _
    push_cast
    ring
  rw [he, map_smul, smul_eq_mul, re_ofReal_mul]
  rfl

theorem spectral_deriv2 (S : SpectralMap) (F : ℂ → Waves) (G : Waves)
    (h : ∀ z, HasDerivAt F (F z * G) z) (s : ℝ) :
    deriv (deriv (fun t : ℝ => (S (F t)).re)) s = (S (F s * G ^ 2)).re := by
  have he : deriv (fun t : ℝ => (S (F t)).re) = fun t : ℝ => (S (F t * G)).re :=
    funext fun t => (S.hasFDerivAt.comp_hasDerivAt _ (h t)).real_of_complex.deriv
  rw [he, sq, ← mul_assoc]
  exact (S.hasFDerivAt.comp_hasDerivAt _ ((h s).mul_const G)).real_of_complex.deriv

theorem direct_deriv2 (S : SpectralMap) (k s : ℝ) :
    deriv (deriv (scaledDirect S k hDamp)) s =
      (S (phaseWave k s * phaseRate k ^ 2)).re := by
  rw [scaledDirect_eq]
  exact spectral_deriv2 S _ _ (hasDerivAt_exp_smul_const _) s

theorem dual_deriv2 (S : SpectralMap) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    deriv (deriv (dual S k hDamp hk)) s =
      (S (transformedFunction k hDamp hk s * zetaFunction k hDamp hk ^ 2)).re :=
  spectral_deriv2 S _ _ (transformedFunction_hasDerivAt k hDamp hk) s

def phaseHat (k s t : ℝ) :=
  ((Real.pi*(hDamp-k))^2 + (Real.pi*t)^2) * weight (hDamp-k) s

def waveHat (k s X : ℝ) :=
  Real.pi^2 * shift k hDamp X * √X * Real.exp (-rate k hDamp X*s)

def dualHat (k s t : ℝ) := waveHat k s (Xwave k t)

theorem phaseHat_eq (k s : ℝ) (t : Spectrum) :
    ‖(phaseWave k s * phaseRate k ^ 2) t‖ = phaseHat k s t.val := by
  rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, norm_mul, norm_pow,
    Complex.sq_norm, phaseWave_apply, Complex.norm_exp]
  simp [phaseRate, phaseHat, Complex.normSq_apply, weight, mul_comm, sq]

theorem dualHat_eq {k : ℝ} (hk : 0 < k) (hk' : k = HDamp ∨ k = hDamp)
    (s : ℝ) (t : Spectrum) :
    ‖(transformedFunction k hDamp hk s * zetaFunction k hDamp hk ^ 2) t‖ =
      dualHat k s t.val := by
  rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, norm_mul, norm_pow,
    transformedFunction_apply, transformed_norm hk]
  change _ * ‖I * Real.pi * zeta k hDamp t.val‖^2 = _
  have hc : 0 ≤ 4/3 - 2*k*hDamp := by rcases hk' with rfl|rfl <;> norm_num [hDamp,HDamp]
  have ht := Xwave_pos hk t.val
  have h0 : 0 ≤ shift k hDamp (Xwave k t.val) :=
    add_nonneg (sq_nonneg _) (mul_nonneg hc ht.le)
  rw [zeta_norm hk, speed, mul_pow, Real.sq_sqrt h0, dualHat, waveHat]
  ring

theorem waveHat_antitone {s : ℝ} (hs : 1 ≤ s) :
    AntitoneOn (waveHat hDamp s) (Ici Xmin) := by
  intro x hx y _ hy
  have hx0 := (Xwave_pos hDamp_pos (5/6)).trans_le (mem_Ici.mp hx)
  have hc : 0 ≤ 4/3 - 2*hDamp*hDamp := by norm_num [hDamp]
  let u := (y-x)/x
  have he : √y ≤ √x * Real.exp (u/2) := by
    simpa [u] using sqrt_affine_exp hx0 hy (le_refl (0:ℝ)) (zero_le_one : (0:ℝ) ≤ 1)
  have hd : shift hDamp hDamp y ≤ shift hDamp hDamp x * Real.exp u :=
    affine_exp hx0 hy (sq_nonneg _) hc
  have hx1 : 3/2 ≤ Real.pi*hDamp*s*x := by
    have hp : 0 < Real.pi*hDamp := mul_pos Real.pi_pos hDamp_pos
    calc
      _ ≤ Real.pi*hDamp*Xmin := Xmin_bound.le
      _ ≤ Real.pi*hDamp*x := mul_le_mul_of_nonneg_left hx hp.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le hs) hx0.le]
  have hf : u + u/2 + -rate hDamp hDamp y*s ≤ -rate hDamp hDamp x*s := by
    have hm : (3/2)*(y-x)/x ≤ Real.pi*hDamp*s*(y-x) := by
      rw [div_le_iff₀ hx0]
      nlinarith [mul_le_mul_of_nonneg_right hx1 (sub_nonneg.mpr hy)]
    unfold u rate
    rw [mul_div_assoc] at hm
    linarith
  have hpos : 0 ≤ shift hDamp hDamp x := add_nonneg (sq_nonneg _) (mul_nonneg hc hx0.le)
  unfold waveHat
  calc
    _ ≤ Real.pi^2 * (shift hDamp hDamp x * Real.exp u) * (√x*Real.exp (u/2)) *
        Real.exp (-rate hDamp hDamp y*s) := by gcongr
    _ = Real.pi^2 * shift hDamp hDamp x * √x *
        Real.exp (u + u/2 + -rate hDamp hDamp y*s) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by gcongr

def peak (s : ℝ) := dualHat hDamp s (if s = 0 then 0 else 5/6)

theorem peak_bound (s : ℝ) (hs : s = 0 ∨ 1 ≤ s) (t : Spectrum) :
    dualHat hDamp s t.val ≤ peak s := by
  rcases hs with rfl|hs
  · have ht : Xwave hDamp t.val ≤ Xwave hDamp 0 := by
      apply div_le_div_of_nonneg_left (by norm_num) (waveDen_pos hDamp_pos _)
      unfold waveDen
      nlinarith
    have hc : 0 ≤ 4/3 - 2*hDamp*hDamp := by norm_num [hDamp]
    have h0 := Xwave_pos hDamp_pos 0
    simp only [peak, dualHat, waveHat, mul_zero, Real.exp_zero, mul_one, ↓reduceIte, shift]
    gcongr
  · have he : Xmin ≤ Xwave hDamp t.val := Xwave_anti hDamp_pos (abs_le.mpr t.property)
    rw [peak, ite_eq_right (by linarith : s ≠ 0)]
    exact waveHat_antitone hs (mem_Ici.mpr le_rfl) he he

theorem phaseHat_bound {k : ℝ} (hk : hDamp ≤ k) {s t : ℝ} (hs : s ≤ t) (x : Spectrum) :
    ‖(phaseWave k t * phaseRate k ^ 2) x‖ ≤ phaseHat k s |x.val| := by
  rw [phaseHat_eq, phaseHat, phaseHat, mul_pow Real.pi |x.val|, sq_abs, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (mul_nonpos_of_nonneg_of_nonpos
    Real.pi_pos.le (sub_nonpos.mpr hk)))

theorem dualHat_bound {k : ℝ} (hk : 0 < k) (hk' : k = HDamp ∨ k = hDamp)
    {s t : ℝ} (hs : s ≤ t) (x : Spectrum) :
    ‖(transformedFunction k hDamp hk t * zetaFunction k hDamp hk ^ 2) x‖ ≤ dualHat k s |x.val| := by
  rw [dualHat_eq hk hk', dualHat, dualHat, waveHat, waveHat,
    show Xwave k |x.val| = Xwave k x.val by simp [Xwave,waveDen]]
  have hc : 0 ≤ 4/3 - 2*k*hDamp := by rcases hk' with rfl|rfl <;> norm_num [hDamp,HDamp]
  have ht := Xwave_pos hk x.val
  have h0 : 0 ≤ shift k hDamp (Xwave k x.val) :=
    add_nonneg (sq_nonneg _) (mul_nonneg hc ht.le)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs
    (neg_nonpos.mpr (rate_pos hk' (abs_le.mpr x.property)).le))

def L_direct (s : ℝ) := finiteCap (phaseHat HDamp s)
def L_dual (s : ℝ) := finiteCap (dualHat HDamp s)
def T_direct := tailCap (fun _ => (Real.pi * (5/6))^2)
def T_dual (s : ℝ) := tailCap (fun _ => peak s)
def Vhat (s : ℝ) := atomCap fourierCoeff (dualHat hDamp s) / 2
def L (s : ℝ) := (L_direct s + L_dual s) / 2
def T (s : ℝ) := (T_direct + T_dual s) / 2

private lemma curv_sum {f g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf : CurvatureBound f s a) (hg : CurvatureBound g s b) :
    CurvatureBound (fun t => f t + g t) s (a+b) := by
  refine ⟨fun t ht => (hf.smooth t ht).add (hg.smooth t ht), ?_⟩
  intro t ht
  have hd (u : ℝ → ℝ) (hu : ContDiffAt ℝ 2 u t) : DifferentiableAt ℝ (deriv u) t :=
    (hu.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have he : deriv (fun x => f x + g x) =ᶠ[𝓝 t] (fun x => deriv f x + deriv g x) := by
    filter_upwards [(hf.smooth t ht).eventually (by decide),
      (hg.smooth t ht).eventually (by decide)] with x h₁ h₂
    exact deriv_fun_add (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide))
  rw [he.deriv_eq, deriv_fun_add (hd f (hf.smooth t ht)) (hd g (hg.smooth t ht)), mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound t ht) (hg.bound t ht))

private lemma curv_mul {f : ℝ → ℝ} {s : Set ℝ} {a : ℝ} (c : ℝ)
    (hf : CurvatureBound f s a) : CurvatureBound (fun t => c * f t) s (|c| * a) := by
  refine ⟨fun t ht => contDiffAt_const.mul (hf.smooth t ht), ?_⟩
  intro t ht
  have he : deriv (fun x => c * f x) =ᶠ[𝓝 t] (fun x => c * deriv f x) := by
    filter_upwards [(hf.smooth t ht).eventually (by decide)] with x h
    exact ((h.differentiableAt (by decide)).hasDerivAt.const_mul c).deriv
  have hd := (((hf.smooth t ht).derivWithin (m := 1) (by decide)).differentiableAt
    (by decide)).hasDerivAt
  rw [he.deriv_eq, (hd.const_mul c).deriv, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.bound t ht) (abs_nonneg _)

private lemma curv_neg {f : ℝ → ℝ} {s : Set ℝ} {a : ℝ} (hf : CurvatureBound f s a) :
    CurvatureBound (fun t => -f t) s a := by
  simpa using curv_mul (-1) hf

private lemma curv_sub {f g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf : CurvatureBound f s a) (hg : CurvatureBound g s b) :
    CurvatureBound (fun t => f t - g t) s (a+b) := by
  simpa only [sub_eq_add_neg] using curv_sum hf (curv_neg hg)

private lemma curv_mono {f : ℝ → ℝ} {s u : Set ℝ} {a b : ℝ}
    (hf : CurvatureBound f s a) (hs : u ⊆ s) (hab : a ≤ b) : CurvatureBound f u b :=
  ⟨fun t ht => hf.smooth t (hs ht), fun t ht =>
    (hf.bound t (hs ht)).trans (by gcongr)⟩

theorem finite_direct_curvature (u : FiniteSpace) (s : ℝ) :
    CurvatureBound (scaledDirect (fSpec u) HDamp hDamp) (Ici s) (L_direct s * ‖u‖ / 2) := by
  refine ⟨fun _ _ => (scaledDirect_smooth _ _ _).contDiffAt, fun t ht => ?_⟩
  rw [direct_deriv2, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (Complex.abs_re_le_norm _).trans (fSpec_bound _ _ _
    (phaseHat_bound (by norm_num [HDamp,hDamp]) ht))

theorem finite_dual_curvature (u : FiniteSpace) (s : ℝ) :
    CurvatureBound (dual (fSpec u) HDamp hDamp HDamp_pos) (Ici s) (L_dual s * ‖u‖ / 2) := by
  refine ⟨fun _ _ => (dual_smooth _ _ _).contDiffAt, fun t ht => ?_⟩
  rw [dual_deriv2, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (Complex.abs_re_le_norm _).trans (fSpec_bound _ _ _
    (dualHat_bound HDamp_pos (Or.inl rfl) ht))

theorem P_dual_curvature (s : ℝ) :
    CurvatureBound (dual spectralPCLM hDamp hDamp hDamp_pos) (Ici s) (Vhat s) := by
  refine ⟨fun _ _ => (dual_smooth _ _ _).contDiffAt, fun t ht => ?_⟩
  rw [dual_deriv2, Vhat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), spectralP_eq_atom]
  exact (Complex.abs_re_le_norm _).trans (atom_bound _ _ _
    (dualHat_bound hDamp_pos (Or.inr rfl) ht))

theorem tail_direct_curvature (w : TailSpace) (s : ℝ) :
    CurvatureBound (scaledDirect (tSpec w) hDamp hDamp) (Ici s) (T_direct * ‖w‖ / 2) := by
  refine ⟨fun _ _ => (scaledDirect_smooth _ _ _).contDiffAt, fun t _ => ?_⟩
  rw [direct_deriv2, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (Complex.abs_re_le_norm _).trans (tSpec_bound _ _ _ ?_)
  intro x u hu hx
  rw [phaseHat_eq]
  simp only [phaseHat, sub_self, mul_zero, show (0:ℝ)^2 = 0 by norm_num,
    zero_add, weight, zero_mul, Real.exp_zero, mul_one]
  rw [mul_pow, mul_pow, ← sq_abs x.val]
  gcongr
  exact hx.trans hu

theorem tail_dual_curvature (w : TailSpace) {s : ℝ} (hs : s = 0 ∨ 1 ≤ s) :
    CurvatureBound (dual (tSpec w) hDamp hDamp hDamp_pos) (Ici s) (T_dual s * ‖w‖ / 2) := by
  refine ⟨fun _ _ => (dual_smooth _ _ _).contDiffAt, fun t ht => ?_⟩
  rw [dual_deriv2, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (Complex.abs_re_le_norm _).trans (tSpec_bound _ _ _ ?_)
  intro x _ _ _
  refine (dualHat_bound hDamp_pos (Or.inr rfl) ht x).trans ?_
  simpa only [dualHat, Xwave, waveDen, sq_abs] using peak_bound s hs x

private lemma profile_nonneg {E : Type} [NormedAddCommGroup E] {u : E} (hu : u ≠ 0)
    {f : ℝ → ℝ} {s M : ℝ} (h : CurvatureBound f (Ici s) (M * ‖u‖ / 2)) :
    0 ≤ M := by
  have h₀ := (abs_nonneg _).trans (h.bound s (mem_Ici.mpr le_rfl))
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ M * ‖u‖) (norm_pos_iff.mpr hu)

theorem bare_curvature {s : ℝ} (hs : s = 0 ∨ 1 ≤ s) (a b : InputCoeff)
    {U W : ℝ} (ha : ‖a.1‖ ≤ U) (hb : ‖b.1‖ ≤ U)
    (hwa : ‖a.2‖ ≤ W) (hwb : ‖b.2‖ ≤ W) :
    CurvatureBound (bare a b hDamp) (Ici s) (L s * U + T s * W) := by
  have hu : origin 1 ≠ 0 := by
    intro he
    have h := congrArg (fun x : FiniteSpace => x 0) he
    exact one_ne_zero (α := ℝ) h
  let i : TailCoord := (⟨⟨25, by decide, by decide⟩, by decide⟩,0)
  let w : TailSpace := lp.single 1 i 1
  have hw : w ≠ 0 := by
    intro he
    have h := congrArg (fun x : TailSpace => x i) he
    simp [w] at h
  have h₁ := profile_nonneg hu (finite_direct_curvature _ s)
  have h₂ := profile_nonneg hu (finite_dual_curvature _ s)
  have h₃ := profile_nonneg hw (tail_direct_curvature _ s)
  have h₄ := profile_nonneg hw (tail_dual_curvature _ hs)
  refine curv_mono (curv_sum (curv_sum (curv_sum (finite_direct_curvature a.1 s)
    (tail_direct_curvature a.2 s)) (finite_dual_curvature b.1 s))
    (tail_dual_curvature b.2 hs)) (Set.Subset.refl _) ?_
  unfold L T
  linarith [mul_le_mul_of_nonneg_left ha h₁, mul_le_mul_of_nonneg_left hb h₂,
    mul_le_mul_of_nonneg_left hwa h₃, mul_le_mul_of_nonneg_left hwb h₄]

/-! ## Finite numerical obligations -/

def levels : Finset ℝ := {0,1,2,12,29/2,23}

structure OperatorCertHypotheses (p q : ℝ) where
  Lplus : FiniteSpace →L[ℝ] FiniteSpace
  Lminus : FiniteSpace →L[ℝ] FiniteSpace
  plus_right : (1-R_op).comp Lplus = 1
  plus_left : Lplus.comp (1-R_op) = 1
  minus_right : (1+R_op).comp Lminus = 1
  minus_left : Lminus.comp (1+R_op) = 1
  plus_bound : ‖Lplus‖ ≤ Nplus
  minus_bound : ‖Lminus‖ ≤ Nminus
  a1_fin : FiniteSpace
  a2_fin : FiniteSpace
  eq1 : a1_fin = R_op a2_fin + r1 p q
  eq2 : a2_fin = R_op a1_fin + r2 p q
  finite_norm : ‖a1_fin‖ + ‖a2_fin‖ ≤ sumNormA
  finite_max : max ‖a1_fin‖ ‖a2_fin‖ + delta_af_bound ≤ 51
  B_bound : B_cap ≤ bB
  C_bound : C_cap ≤ 7/10^15
  D_bound : D_cap ≤ delta
  A_bound : repCap ≤ 244473/10^15
  K_bound : K_cap ≤ KTV
  Y_bound : 2 * Y_cap p q ≤ YT_sum
  finite_curvature : ∀ s ∈ levels, L s ≤ finiteColumn s
  tail_curvature : ∀ s ∈ levels, T s ≤ LJMod36AtomicCert.tailColumn s
  first_barrier : Vhat (29/2) ≤ 13/10000
  last_barrier : Vhat 23 ≤ 4/10^6
  first_target : physCurvature p q (29/2) ≤ 1/10^14
  last_target : physCurvature p q 23 ≤ 1/10^20

variable {p q : ℝ}

def finiteRef (H : OperatorCertHypotheses p q) : Blocks := ⟨H.a1_fin,H.a2_fin,0,0⟩

structure Certified (H : OperatorCertHypotheses p q) (z : Blocks) : Prop where
  solves : Solves p q z
  origin1 : z.u1 0 = C0Val
  origin2 : z.u2 0 = C0Val
  w1_le : ‖z.w1‖ ≤ a_tail_bound
  w2_le : ‖z.w2‖ ≤ a_tail_bound
  u1_le : ‖z.u1 - H.a1_fin‖ ≤ delta_af_bound
  u2_le : ‖z.u2 - H.a2_fin‖ ≤ delta_af_bound

theorem schur_solution (H : OperatorCertHypotheses p q) :
    ∃ z, Certified H z ∧ ∀ z', Solves p q z' → z' = z := by
  obtain ⟨hs,hd⟩ := targets_norm p q H.Y_bound H.K_bound
  obtain ⟨z,h,hu,hw₁,hw₂,hf₁,hf₂⟩ :=
    lj_mod36_schur_error_bounds R_op B_op C_op A_op D_op H.Lplus H.Lminus
      H.plus_right H.plus_left H.minus_right H.minus_left H.plus_bound H.minus_bound
      (B_op_norm.trans H.B_bound) (D_op_norm.trans H.D_bound) (C_op_norm.trans H.C_bound)
      (A_op_norm.trans H.A_bound) _ _ _ _ H.a1_fin H.a2_fin H.eq1 H.eq2 H.finite_norm hs hd
  have hz : Solves p q z := h
  exact ⟨z, ⟨hz,hz.origin.1,hz.origin.2,hw₁,hw₂,hf₁,hf₂⟩,hu⟩

theorem Certified.finite_norm {H : OperatorCertHypotheses p q} {z : Blocks} (h : Certified H z) :
    ‖z.u1‖ ≤ 51 ∧ ‖z.u2‖ ≤ 51 := by
  have h₂ := H.finite_max
  constructor
  · linarith [norm_le_norm_sub_add z.u1 H.a1_fin, h.u1_le, le_max_left ‖H.a1_fin‖ ‖H.a2_fin‖]
  · linarith [norm_le_norm_sub_add z.u2 H.a2_fin, h.u2_le, le_max_right ‖H.a1_fin‖ ‖H.a2_fin‖]

def JR_fin (H : OperatorCertHypotheses p q) := JR_exact p q (finiteRef H)
def JH_fin (H : OperatorCertHypotheses p q) := JH_exact p q (finiteRef H)
def correctionR (H : OperatorCertHypotheses p q) (z : Blocks) (s : ℝ) :=
  JR_exact p q z s - JR_fin H s
def correctionH (H : OperatorCertHypotheses p q) (z : Blocks) (s : ℝ) :=
  JH_exact p q z s - JH_fin H s

def remainderR (p q : ℝ) (z : Blocks) (s : ℝ) := JR_exact p q z s - C_abs * sineProduct s
def remainderH (p q : ℝ) (z : Blocks) (s : ℝ) := JH_exact p q z s - C_abs * sineProduct s

theorem JR_differentiable (p q : ℝ) (z : Blocks) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (JR_exact p q z) s :=
  ((primal_regular p q).1 _ _ hs).fun_sub
    ((side_smooth _ _ _ _ (n := 1)).differentiable (by decide) _)

theorem JH_differentiable (p q : ℝ) (z : Blocks) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (JH_exact p q z) s :=
  (((dual_regular p q).1 _ _ hs).fun_sub
    ((side_smooth _ _ _ _ (n := 1)).differentiable (by decide) _)).neg

theorem finiteRef_hermite (H : OperatorCertHypotheses p q) (i : Fin 10) :
    let s := radius (fNode i)
    (JR_fin H s = 0 ∧ deriv (JR_fin H) s = 0) ∧
    (JH_fin H s = 0 ∧ deriv (JH_fin H) s = 0) := by
  have h₁ : FiniteEquation (left (finiteRef H)) (right (finiteRef H)) C_abs (primal p q) := by
    change H.a1_fin = R_op H.a2_fin + B_op 0 + r1 p q
    rw [map_zero,add_zero,H.eq1]
  have h₂ : FiniteEquation (right (finiteRef H)) (left (finiteRef H)) (-C_abs) (dualTarget p q) := by
    rw [FiniteEquation, ← r2_eq]
    change H.a2_fin = R_op H.a1_fin + B_op 0 + r2 p q
    rw [map_zero,add_zero,H.eq2]
  refine ⟨finiteHermite (primal_regular p q) h₁ (finiteOrigin h₂) i, ?_⟩
  obtain ⟨hv,hd⟩ := finiteHermite (dual_regular p q) h₂ (finiteOrigin h₁) i
  let f := difference (right (finiteRef H)) (left (finiteRef H)) (-C_abs) (dualTarget p q) hDamp
  change -f (radius (fNode i)) = 0 ∧ deriv (-f) (radius (fNode i)) = 0
  rw [deriv.neg]
  exact ⟨congrArg Neg.neg hv |>.trans neg_zero, congrArg Neg.neg hd |>.trans neg_zero⟩

/-- Truncation is collocated at exactly the finite nodes. -/
theorem correction_hermite_nodes {H : OperatorCertHypotheses p q} {z : Blocks}
    (h : Certified H z) (i : Fin 10) :
    let s := radius (fNode i)
    (correctionR H z s = 0 ∧ deriv (correctionR H z) s = 0) ∧
    (correctionH H z s = 0 ∧ deriv (correctionH H z) s = 0) := by
  have hs := radius_pos (fNode i)
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := finiteRef_hermite H i
  have hp : JR_exact p q z (radius (fNode i)) = 0 ∧
      deriv (JR_exact p q z) (radius (fNode i)) = 0 := exact_primal_hermite_nodes h.solves _
  have hd : JH_exact p q z (radius (fNode i)) = 0 ∧
      deriv (JH_exact p q z) (radius (fNode i)) = 0 := exact_dual_hermite_nodes h.solves _
  have hR : DifferentiableAt ℝ (JR_fin H) _ := JR_differentiable _ _ _ hs
  have hH : DifferentiableAt ℝ (JH_fin H) _ := JH_differentiable _ _ _ hs
  unfold correctionR correctionH
  simp only [deriv_fun_sub (JR_differentiable _ _ _ hs) hR,
    deriv_fun_sub (JH_differentiable _ _ _ hs) hH, hp.1, hp.2, hd.1, hd.2, h₁,h₂,h₃,h₄,sub_zero,
    and_self]

theorem sineProduct_jet (n : Node) :
    sineProduct (radius n) = 0 ∧ HasDerivAt sineProduct 0 (radius n) := by
  have h := (double_zero n.property.2).2
  change HasDerivAt P_complex 0 _ at h
  rw [← Complex.ofReal_intCast] at h
  constructor
  · apply Complex.ofReal_injective
    rw [← P_complex_ofReal, radius, ofReal_intCast, P_node, ofReal_zero]
  · simpa only [P_complex_ofReal, ofReal_re, zero_re, radius] using h.real_of_complex

theorem remainder_hermite_nodes {z : Blocks} (h : Solves p q z) (n : Node) :
    let s := radius n
    (remainderR p q z s = 0 ∧ deriv (remainderR p q z) s = 0) ∧
    (remainderH p q z s = 0 ∧ deriv (remainderH p q z) s = 0) := by
  obtain ⟨hv,hd⟩ := sineProduct_jet n
  have hh : HasDerivAt (fun t => C_abs*sineProduct t) 0 (radius n) := by
    simpa only [mul_zero] using hd.const_mul C_abs
  have hs := radius_pos n
  have hp : JR_exact p q z (radius n) = 0 ∧
      deriv (JR_exact p q z) (radius n) = 0 := exact_primal_hermite_nodes h n
  have hw : JH_exact p q z (radius n) = 0 ∧
      deriv (JH_exact p q z) (radius n) = 0 := exact_dual_hermite_nodes h n
  unfold remainderR remainderH
  simp only [deriv_fun_sub (JR_differentiable _ _ _ hs) hh.differentiableAt,
    deriv_fun_sub (JH_differentiable _ _ _ hs) hh.differentiableAt, hp.1, hp.2, hw.1, hw.2,
    hv, hh.deriv, mul_zero, sub_zero, and_self]

def deltaLeft (H : OperatorCertHypotheses p q) (z : Blocks) : InputCoeff :=
  (z.u1 - H.a1_fin,z.w1)
def deltaRight (H : OperatorCertHypotheses p q) (z : Blocks) : InputCoeff :=
  (z.u2 - H.a2_fin,z.w2)

theorem correctionR_eq (H : OperatorCertHypotheses p q) (z : Blocks) :
    correctionR H z = fun s => -bare (deltaLeft H z) (deltaRight H z) hDamp s := by
  funext s
  simp only [correctionR, JR_fin, JR_exact, difference, side, bare, scaledDirect, direct, dual,
    deltaLeft, deltaRight, left, right, finiteRef, map_sub, map_zero, sub_apply, sub_re,
    zero_apply, zero_re]
  ring

theorem correctionH_eq (H : OperatorCertHypotheses p q) (z : Blocks) :
    correctionH H z = bare (deltaRight H z) (deltaLeft H z) hDamp := by
  funext s
  simp only [correctionH, JH_fin, JH_exact, difference, side, bare, scaledDirect, direct, dual,
    deltaLeft, deltaRight, left, right, finiteRef, map_sub, map_zero, sub_apply, sub_re,
    zero_apply, zero_re]
  ring

def gridFloor (s : ℝ) :=
  if 23 ≤ s then 23 else if 29/2 ≤ s then 29/2 else if 12 ≤ s then 12
  else if 2 ≤ s then 2 else if 1 ≤ s then 1 else (0:ℝ)

theorem gridFloor_spec {s : ℝ} (hs : 0 ≤ s) : gridFloor s ∈ levels ∧
    (gridFloor s = 0 ∨ 1 ≤ gridFloor s) ∧ gridFloor s ≤ s ∧
    finiteColumn (gridFloor s) = finiteColumn s ∧
    LJMod36AtomicCert.tailColumn (gridFloor s) = LJMod36AtomicCert.tailColumn s := by
  unfold gridFloor
  split_ifs <;> norm_num [levels, finiteColumn, LJMod36AtomicCert.tailColumn] <;>
    split_ifs <;> norm_num <;> grind

theorem correction_curvature {H : OperatorCertHypotheses p q} {z : Blocks} (h : Certified H z)
    {s : ℝ} (hs : 0 ≤ s) :
    CurvatureBound (correctionR H z) (Ici s) (tail_curv_err s) ∧
    CurvatureBound (correctionH H z) (Ici s) (tail_curv_err s) := by
  obtain ⟨hg,hg',hle,hl,ht⟩ := gridFloor_spec hs
  have he : L (gridFloor s)*delta_af_bound + T (gridFloor s)*a_tail_bound ≤ tail_curv_err s := by
    rw [tail_curv_err, ← hl, ← ht]
    exact add_le_add (mul_le_mul_of_nonneg_right (H.finite_curvature _ hg)
      ((norm_nonneg _).trans h.u1_le)) (mul_le_mul_of_nonneg_right (H.tail_curvature _ hg)
        ((norm_nonneg _).trans h.w1_le))
  rw [correctionR_eq, correctionH_eq]
  exact ⟨curv_mono (curv_neg (bare_curvature hg' (deltaLeft H z) (deltaRight H z)
    h.u1_le h.u2_le h.w1_le h.w2_le)) (Ici_subset_Ici.mpr hle) he,
    curv_mono (bare_curvature hg' (deltaRight H z) (deltaLeft H z)
      h.u2_le h.u1_le h.w2_le h.w1_le) (Ici_subset_Ici.mpr hle) he⟩

theorem remainderR_eq (p q : ℝ) (z : Blocks) : remainderR p q z = fun s =>
    target p q 5 2 hDamp s - bare (left z) (right z) hDamp s -
      C_abs * dual spectralPCLM hDamp hDamp hDamp_pos s := by
  funext s
  simp only [remainderR, JR_exact, difference, primal, side, scaledDirect, direct_P, sub_self,
    show weight 0 s = 1 by simp [weight]]
  ring

theorem remainderH_eq (p q : ℝ) (z : Blocks) : remainderH p q z = fun s =>
    target p q (-6) (-3) hDamp s + bare (right z) (left z) hDamp s -
      C_abs * dual spectralPCLM hDamp hDamp hDamp_pos s := by
  funext s
  simp only [remainderH, JH_exact, difference, dualTarget, side, scaledDirect, direct_P, sub_self,
    show weight 0 s = 1 by simp [weight]]
  ring

theorem remainder_curvature {H : OperatorCertHypotheses p q} {z : Blocks} (h : Certified H z)
    {s M : ℝ} (hg : s ∈ levels) (hs : 1 ≤ s)
    (hm : physCurvature p q s + (finiteColumn s * 51 +
      LJMod36AtomicCert.tailColumn s * (38/10^9)) + C_abs * Vhat s ≤ M) :
    CurvatureBound (remainderR p q z) (Ici s) M ∧ CurvatureBound (remainderH p q z) (Ici s) M := by
  have h₁ := h.finite_norm.1
  have h₂ := h.finite_norm.2
  have hw₁ := h.w1_le.trans lj_mod36_tail_and_finite_error_certified.1.le
  have hw₂ := h.w2_le.trans lj_mod36_tail_and_finite_error_certified.1.le
  have he : physCurvature p q s + (L s * 51 + T s * (38/10^9)) + |C_abs| * Vhat s ≤ M := by
    rw [abs_of_pos (by norm_num [C_abs] : 0 < C_abs)]
    refine le_trans ?_ hm
    gcongr
    · exact H.finite_curvature _ hg
    · exact H.tail_curvature _ hg
  have hb := curv_mul C_abs (P_dual_curvature s)
  have hp := zero_lt_one.trans_le hs
  rw [remainderR_eq, remainderH_eq]
  exact ⟨curv_mono (curv_sub (curv_sub
    (target_curvature p q (i := 5) (j := 2) (by decide) (by decide) hp)
    (bare_curvature (Or.inr hs) (left z) (right z) h₁ h₂ hw₁ hw₂)) hb) (Subset.refl _) he,
    curv_mono (curv_sub (curv_sum
      (target_curvature p q (i := -6) (j := -3) (by decide) (by decide) hp)
      (bare_curvature (Or.inr hs) (right z) (left z) h₂ h₁ hw₂ hw₁)) hb) (Subset.refl _) he⟩

theorem first_remainder_curvature {H : OperatorCertHypotheses p q} {z : Blocks} (h : Certified H z) :
    CurvatureBound (remainderR p q z) (Ici (29/2)) firstTailRemainder ∧
    CurvatureBound (remainderH p q z) (Ici (29/2)) firstTailRemainder := by
  apply remainder_curvature h (by simp [levels]) (by norm_num)
  have ha := H.first_barrier
  norm_num [finiteColumn, LJMod36AtomicCert.tailColumn, firstTailRemainder, C_abs]
  linarith [H.first_target]

theorem last_remainder_curvature {H : OperatorCertHypotheses p q} {z : Blocks} (h : Certified H z) :
    CurvatureBound (remainderR p q z) (Ici 23) lastTailRemainder ∧
    CurvatureBound (remainderH p q z) (Ici 23) lastTailRemainder := by
  apply remainder_curvature h (by simp [levels]) (by norm_num)
  have ha := H.last_barrier
  norm_num [finiteColumn, LJMod36AtomicCert.tailColumn, lastTailRemainder, C_abs]
  linarith [H.last_target]

theorem JR_exact_profile (p q : ℝ) (z : Blocks) {s : ℝ} (hs : 0 < s) :
    JR_exact p q z s = weight hDamp s * (V_short_profile p q s -
      rawPairProfile (left z) (right z) (-C_abs) C_abs s) := by
  rw [JR_exact, difference, primal, target_eq, V_short_moments p q hs, mul_sub, rawPairProfile_side]

theorem JH_exact_profile (p q : ℝ) (z : Blocks) {s : ℝ} (hs : 0 ≤ s) :
    JH_exact p q z s = weight hDamp s * (W_short_profile p q s +
      rawPairProfile (right z) (left z) C_abs (-C_abs) s) := by
  rw [JH_exact, difference, dualTarget, target_eq, W_short_moments p q hs,
    ← rawPairProfile_side, neg_neg]
  ring

theorem raw_hermite_nodes {z : Blocks} (h : Solves p q z) (m : Node) :
    let f := rawPairProfile (left z) (right z) (-C_abs) C_abs
    let g := rawPairProfile (right z) (left z) C_abs (-C_abs)
    let s := radius m
    (f s = V_short_profile p q s ∧ deriv f s = deriv (V_short_profile p q) s) ∧
    (g s = -W_short_profile p q s ∧ deriv g s = -deriv (W_short_profile p q) s) := by
  let f := rawPairProfile (left z) (right z) (-C_abs) C_abs
  let g := rawPairProfile (right z) (left z) C_abs (-C_abs)
  have hs := radius_pos m
  have hf : DifferentiableAt ℝ f (radius m) :=
    (rawPairProfile_smooth _ _ _ _ (n := 1)).differentiable (by decide) _
  have hg : DifferentiableAt ℝ g (radius m) :=
    (rawPairProfile_smooth _ _ _ _ (n := 1)).differentiable (by decide) _
  obtain ⟨h₁,h₂⟩ := exact_primal_hermite_nodes h m
  obtain ⟨h₃,h₄⟩ := exact_dual_hermite_nodes h m
  have he₁ : V_short_profile p q =ᶠ[𝓝 (radius m)] fun s => damp hDamp s * JR_exact p q z s + f s := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [JR_exact_profile _ _ _ ht, ← mul_assoc, mul_comm (damp _ _), weight_cancel, one_mul]
    exact sub_add_cancel _ _ |>.symm
  have he₂ : W_short_profile p q =ᶠ[𝓝 (radius m)] fun s => damp hDamp s * JH_exact p q z s - g s := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [JH_exact_profile _ _ _ (mem_Ioi.mp ht).le, ← mul_assoc, mul_comm (damp _ _), weight_cancel, one_mul]
    exact add_sub_cancel_right _ _ |>.symm
  have hc : DifferentiableAt ℝ (damp hDamp) (radius m) := by unfold damp; fun_prop
  change JR_exact p q z (radius m) = 0 at h₁
  change deriv (JR_exact p q z) (radius m) = 0 at h₂
  change JH_exact p q z (radius m) = 0 at h₃
  change deriv (JH_exact p q z) (radius m) = 0 at h₄
  have hR := JR_differentiable p q z hs
  have hH := JH_differentiable p q z hs
  change (f _ = _ ∧ deriv f _ = _) ∧ (g _ = _ ∧ deriv g _ = _)
  rw [he₁.eq_of_nhds, he₂.eq_of_nhds, he₁.deriv_eq, he₂.deriv_eq,
    deriv_fun_add (hc.fun_mul hR) hf, deriv_fun_sub (hc.fun_mul hH) hg,
    deriv_fun_mul hc hR, deriv_fun_mul hc hH, h₁, h₂, h₃, h₄]
  simp

theorem weightedMoment_nat (v : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    weightedMoment v n s = Real.exp ((Real.pi*v-cScale)*s) * vs n (cScale*s) := by
  rw [weightedMoment, moment_nat n (mul_pos cScale_pos hs), weight, ← mul_assoc,
    ← Real.exp_add, sub_mul, sub_eq_add_neg]

theorem weightedMoment_neg (v : ℝ) (n : ℕ) (s : ℝ) :
    weightedMoment v (-(n:ℤ)) s =
      Real.exp ((Real.pi*v-cScale)*s) * scaledExpInt n (cScale*s) := by
  rw [weightedMoment, moment_neg, weight, ← mul_assoc, ← Real.exp_add, sub_mul, sub_eq_add_neg]

theorem negativeMoment_continuous {n : ℤ} (hn : n < -1) :
    ContinuousOn (moment n) (Ici 0) := by
  refine continuousOn_of_dominated (F := fun x t : ℝ => t^n * Real.exp (-x*t))
    (μ := volume.restrict (Ioi 1)) (bound := fun t => t ^ (n:ℝ))
    (fun _ _ => Measurable.aestronglyMeasurable (by fun_prop)) ?_
    (integrableOn_Ioi_rpow_of_lt (by exact_mod_cast hn : (n:ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)) (Eventually.of_forall fun _ => by fun_prop)
  intro x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_intCast]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ht'.le))

theorem W_short_continuous (p q : ℝ) : ContinuousOn (W_short_profile p q) (Ici 0) := by
  have h (n : ℤ) (hn : n < -1) :
      ContinuousOn (fun s => moment n (cScale*s)) (Ici 0) :=
    (negativeMoment_continuous hn).comp (by fun_prop) (fun _ hx => mul_nonneg cScale_pos.le hx)
  exact ((continuousOn_const.mul (h (-6) (by decide))).sub
    (continuousOn_const.mul (h (-3) (by decide)))).congr (fun _ hs => W_short_moments p q hs)

theorem JH_exact_continuous (p q : ℝ) (z : Blocks) : ContinuousOn (JH_exact p q z) (Ici 0) := by
  have hc := (rawPairProfile_smooth (right z) (left z) C_abs (-C_abs) (n := 1)).continuous
  exact ((show ContinuousOn (weight hDamp) (Ici 0) by unfold weight; fun_prop).mul
    ((W_short_continuous p q).add hc.continuousOn)).congr (fun _ hs => JH_exact_profile p q z hs)

theorem correction_hermite_of_lt_25 {H : OperatorCertHypotheses p q} {z : Blocks}
    (h : Certified H z) (m : Node) (hm : m.val < 25) :
    (correctionR H z m.val = 0 ∧ deriv (correctionR H z) m.val = 0) ∧
    (correctionH H z m.val = 0 ∧ deriv (correctionH H z) m.val = 0) := by
  obtain ⟨i,hi⟩ := not_not.mp (mt (tail_iff_not_finite m).mpr (not_le_of_gt hm))
  rw [show m = fNode i from Subtype.ext hi.symm]
  exact correction_hermite_nodes h i

/-- At a tail node the omitted equations appear as the negative reference jet. -/
theorem correction_node_residual {H : OperatorCertHypotheses p q} {z : Blocks}
    (h : Certified H z) (m : Node) :
    (correctionR H z m.val = -JR_fin H m.val ∧
      deriv (correctionR H z) m.val = -deriv (JR_fin H) m.val) ∧
    (correctionH H z m.val = -JH_fin H m.val ∧
      deriv (correctionH H z) m.val = -deriv (JH_fin H) m.val) := by
  have hs : 0 < (m.val:ℝ) := radius_pos m
  have hp := exact_primal_hermite_nodes h.solves m
  have hd := exact_dual_hermite_nodes h.solves m
  have hR : DifferentiableAt ℝ (JR_fin H) _ := JR_differentiable _ _ _ hs
  have hH : DifferentiableAt ℝ (JH_fin H) _ := JH_differentiable _ _ _ hs
  unfold correctionR correctionH
  simp only [deriv_fun_sub (JR_differentiable _ _ _ hs) hR,
    deriv_fun_sub (JH_differentiable _ _ _ hs) hH, hp.1, hp.2, hd.1, hd.2, zero_sub, and_self]

end LJMod36Operators
