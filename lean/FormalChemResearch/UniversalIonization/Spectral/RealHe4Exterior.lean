module

public import FormalChemResearch.UniversalIonization.Spectral.RealMollifier
public import FormalChemResearch.UniversalIonization.Operator.Variational.BindingWeightContinuous

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open OAI.CoulombAtom MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace

namespace AtomicIonization.Unconditional
namespace He4Exterior

def screening (r : ℝ) := 4 / (r + 4)

def pairCredit (r : ℝ) := screening r / 2 - screening r ^ 2 / 8

private lemma split_two (x y : Space) (h : x ≠ y) :
    screening ‖x‖ * screening ‖y‖ / 4 ≤ 1 / ‖x - y‖ := by
  have hxy := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  unfold screening
  field_simp
  nlinarith [norm_sub_le x y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

private lemma split_algebra (u : Fin 4 → ℝ) :
    (∑ i, (u i / 2 - u i ^ 2 / 8)) - 1/2 ≤
      (1/2 : ℝ) * ∑ i, ∑ j, if i ≠ j then u i * u j / 4 else 0 := by
  have he (i : Fin 4) :
      (∑ j, if i ≠ j then u i * u j / 4 else 0) =
        u i * (∑ j, u j) / 4 - u i ^ 2 / 4 := by
    rw [Finset.mul_sum, Finset.sum_div]
    have he' (j : Fin 4) : (if i ≠ j then u i * u j / 4 else 0) =
        u i * u j / 4 - (if i = j then u i ^ 2 / 4 else 0) := by
      by_cases hij : i = j <;> simp [hij, sq]
    simp_rw [he']
    simp [Finset.sum_sub_distrib]
  simp_rw [he]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  nlinarith [sq_nonneg ((∑ i, u i) - 2)]

/-- The collision hypothesis is essential for the totalized reciprocal. -/
theorem pair_split (x : Configuration 4) (hx : Function.Injective x) :
    (∑ i, pairCredit ‖x i‖) - 1/2 ≤
      ∑ i, ∑ j, if i < j then 1 / ‖x i - x j‖ else 0 := by
  rw [sum_pairs_half (fun i j => 1 / ‖x i - x j‖)
    (by intro i j; rw [norm_sub_rev])]
  refine (split_algebra (fun i => screening ‖x i‖)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  split_ifs with h
  · exact split_two _ _ (hx.ne h)
  · exact le_rfl

private lemma ae_injective : ∀ᵐ x : Configuration 4, Function.Injective x := by
  have h (i j : Fin 4) : ∀ᵐ x : Configuration 4, i ≠ j → x i ≠ x j := by
    by_cases hij : i = j
    · simp [hij]
    · exact (configuration_pair_ne i j hij).mono fun _ hx _ => hx
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
  exact fun i j he => by_contra fun hne => hx i j hne he

def polynomial (x : ℝ) := 192*x^4 + 3824*x^3 + 1572*x^2 - 47531*x + 74060

theorem polynomial_sos (x : ℝ) : polynomial x =
    192*x^4 + 3824*(x-2)^2*(x+4) + 1572*(x-1)^2 + 1501*x + 11304 := by
  unfold polynomial
  ring

theorem polynomial_pos {x : ℝ} (hx : 0 < x) : 0 < polynomial x := by
  rw [polynomial_sos]
  positivity

theorem radial_lower {r : ℝ} (hr : 7/4 < r) :
    -(1/5 : ℝ) ≤ (1 / (2 * (r - 7/4)) - 1/8) - 2/r + pairCredit r := by
  let x := r - 7/4
  have hx : 0 < x := sub_pos.mpr hr
  have he : (1 / (2 * (r - 7/4)) - 1/8) - 2/r + pairCredit r + 1/5 =
      polynomial x / (40 * x * (4*x + 7) * (4*x + 23)^2) := by
    rw [show r = x + 7/4 by dsimp [x]; ring, add_sub_cancel_right]
    unfold pairCredit screening polynomial
    field_simp
    ring
  have hp := polynomial_pos hx
  have hpos : 0 < polynomial x / (40 * x * (4*x + 7) * (4*x + 23)^2) := by positivity
  linarith

def coeff (r : ℝ) := (-(r - 7/4)⁻¹ + r⁻¹ + 1/2) / r

def coeffDeriv (r : ℝ) :=
  ((1 / (r - 7/4)^2 - 1/r^2) * r - (-(r - 7/4)⁻¹ + r⁻¹ + 1/2)) / r^2

def field (x : Space) : Space := coeff ‖x‖ • x

theorem field_eq (x : Space) :
    field x = (-(1 / (‖x‖ - 7/4)) + 1 / ‖x‖ + 1/2) • (‖x‖⁻¹ • x) := by
  simp only [field, coeff, div_eq_mul_inv, one_mul, smul_smul]

def smoothField (x : Space) : Space :=
  Real.smoothTransition (40 * (‖x‖ - 71/40)) • field x

theorem smoothField_zero {x : Space} (hx : ‖x‖ ≤ 71/40) : smoothField x = 0 := by
  rw [smoothField, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

theorem smoothField_eq {x : Space} (hx : 9/5 ≤ ‖x‖) : smoothField x = field x := by
  rw [smoothField, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

theorem smoothField_smooth : ContDiff ℝ ∞ smoothField := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : ‖x‖ < 71/40
  · apply (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact smoothField_zero (le_of_lt hy)
  have hr : 0 < ‖x‖ := by linarith
  have hn : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖) x :=
    contDiffAt_id.norm ℝ (norm_pos_iff.mp hr)
  have hc : ContDiffAt ℝ ∞ (fun y : Space => coeff ‖y‖) x := by
    have hd : ‖x‖ - 7/4 ≠ 0 := by linarith
    exact ((((hn.sub contDiffAt_const).inv hd).neg.add
      (hn.inv hr.ne')).add contDiffAt_const).div hn hr.ne'
  have ht : ContDiffAt ℝ ∞ (fun y : Space => Real.smoothTransition (40 * (‖y‖ - 71/40))) x :=
    (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp x
      (contDiffAt_const.mul (hn.sub contDiffAt_const))
  exact ht.smul (hc.smul contDiffAt_id)

private lemma coeff_hasDerivAt {r : ℝ} (hr : 7/4 < r) :
    HasDerivAt coeff (coeffDeriv r) r := by
  have h : r ≠ 0 := by linarith
  have hd : r - 7/4 ≠ 0 := (sub_pos.mpr hr).ne'
  have hi := hasDerivAt_id r
  have hh := (((((hi.sub_const (7/4)).inv hd).neg.add (hi.inv h)).add_const
    (1/2 : ℝ)).div hi h)
  convert hh using 1
  · rfl
  change coeffDeriv r = ((-(-1 / (r - 7/4)^2) + -1 / r^2) * r -
    (-(r - 7/4)⁻¹ + r⁻¹ + 1/2) * 1) / r^2
  unfold coeffDeriv
  ring

def divergence (B : Space → Space) (x : Space) : ℝ :=
  ∑ a : Fin 3, fderiv ℝ (fun y => B y a) x (EuclideanSpace.single a 1)

private lemma field_partial (a : Fin 3) {x : Space} (hx : 7/4 < ‖x‖) :
    fderiv ℝ (fun y => field y a) x (EuclideanSpace.single a 1) =
      coeff ‖x‖ + coeffDeriv ‖x‖ / ‖x‖ * (x a)^2 := by
  have hr : 0 < ‖x‖ := by linarith
  have hn := (Real.hasDerivAt_sqrt (by positivity : ‖x‖ ^ 2 ≠ 0)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hn
  have hd := (coeff_hasDerivAt hx).comp_hasFDerivAt x hn
  have hh := ((EuclideanSpace.proj a).hasFDerivAt (x := x)).mul hd
  have he : (fun y => field y a) = (EuclideanSpace.proj a : Space → ℝ) *
      (coeff ∘ fun y : Space => ‖y‖) := by
    funext y
    exact mul_comm _ _
  rw [he, hh.fderiv]
  have hsing : (EuclideanSpace.single a (1 : ℝ)) a = 1 := by simp
  simp only [add_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, EuclideanSpace.proj, PiLp.proj_apply, hsing,
    Function.comp_apply, nsmul_eq_mul]
  push_cast
  ring

theorem field_identity {x : Space} (hx : 7/4 < ‖x‖) :
    (1/2 : ℝ) * (divergence field x - ‖field x‖ ^ 2) =
      1 / (2 * (‖x‖ - 7/4)) - 1/8 := by
  have hr : 0 < ‖x‖ := by linarith
  have hd := sub_pos.mpr hx
  unfold divergence
  simp_rw [fun a => field_partial a hx]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_coordinate_sq, field, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  unfold coeff coeffDeriv
  generalize ‖x‖ - 7/4 = y at hd ⊢
  field_simp
  ring

theorem smoothField_identity {x : Space} (hx : 9/5 < ‖x‖) :
    (1/2 : ℝ) * (divergence smoothField x - ‖smoothField x‖ ^ 2) =
      1 / (2 * (‖x‖ - 7/4)) - 1/8 := by
  have he : divergence smoothField x = divergence field x := by
    apply Finset.sum_congr rfl; intro a _
    have he' : (fun y => smoothField y a) =ᶠ[𝓝 x] fun y => field y a := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      rw [smoothField_eq (le_of_lt hy)]
    rw [he'.fderiv_eq]
  rw [he, smoothField_eq hx.le]
  exact field_identity (by linarith)

def liftField {N : ℕ} (i : Fin N) (a : Fin 3) (x : Configuration N) : ℝ :=
  smoothField (x i) a

private lemma liftField_smooth {N : ℕ} (i : Fin N) (a : Fin 3) :
    ContDiff ℝ ∞ (liftField i a) :=
  (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff.comp (smoothField_smooth.comp (electronProjection i).contDiff)

private lemma liftField_derivative {N : ℕ} (i : Fin N) (a : Fin 3) (x : Configuration N) :
    fderiv ℝ (liftField i a) x (direction i a) =
      fderiv ℝ (fun z => smoothField z a) (x i) (EuclideanSpace.single a 1) := by
  have hd : ContDiff ℝ ∞ (fun z => smoothField z a) :=
    (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff.comp smoothField_smooth
  change fderiv ℝ ((fun z => smoothField z a) ∘ electronProjection i) x _ = _
  rw [(((hd.differentiable (by simp)) (electronProjection i x)).hasFDerivAt.comp x
    (electronProjection i).hasFDerivAt).fderiv]
  simp [electronProjection, direction]

def remainder {N : ℕ} (f : Configuration N → ℂ) (i : Fin N) (a : Fin 3)
    (x : Configuration N) : ℝ :=
  ‖fderiv ℝ f x (direction i a)‖ ^ 2 -
    (fderiv ℝ (liftField i a) x (direction i a) - liftField i a x ^ 2) * ‖f x‖ ^ 2

private lemma remainder_integral {N : ℕ} {f : Configuration N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : Fin N) (a : Fin 3) :
    Integrable (remainder f i a) ∧ 0 ≤ ∫ x, remainder f i a x := by
  let v := direction i a
  let b := liftField i a
  have hb : ContDiff ℝ ∞ b := liftField_smooth i a
  have ik : Integrable (fun x => ‖fderiv ℝ f x v‖ ^ 2) :=
    ((smooth_derivative_continuous hf v).norm.pow 2).integrable_of_hasCompactSupport
      (compact_norm_sq (compact_derivative hc v))
  have hq : Continuous (fun x => ‖f x‖ ^ 2) := hf.continuous.norm.pow 2
  have ib : Integrable (fun x => b x ^ 2 * ‖f x‖ ^ 2) :=
    ((hb.continuous.pow 2).mul hq).integrable_of_hasCompactSupport (compact_norm_sq hc).mul_left
  have idb : Integrable (fun x => fderiv ℝ b x v * ‖f x‖ ^ 2) :=
    (((hb.continuous_fderiv (by simp)).clm_apply continuous_const).mul hq
      ).integrable_of_hasCompactSupport (compact_norm_sq hc).mul_left
  have he : remainder f i a = fun x =>
      ‖fderiv ℝ f x v‖ ^ 2 + b x ^ 2 * ‖f x‖ ^ 2 - fderiv ℝ b x v * ‖f x‖ ^ 2 := by
    funext x
    unfold remainder
    dsimp [b, v]
    ring
  rw [he]
  refine ⟨(ik.add ib).sub idb, ?_⟩
  have hp : Integrable (fun x => ‖fderiv ℝ f x v‖ ^ 2 + b x ^ 2 * ‖f x‖ ^ 2) := ik.add ib
  rw [integral_sub hp idb, integral_add ik ib, ← square_completion_integral hf hc hb v]
  exact integral_nonneg fun _ => sq_nonneg _

private lemma remainder_sum {N : ℕ} (f : Configuration N → ℂ) (i : Fin N)
    (x : Configuration N) :
    (∑ a, remainder f i a x) = (∑ a, ‖fderiv ℝ f x (direction i a)‖ ^ 2) -
      (divergence smoothField (x i) - ‖smoothField (x i)‖ ^ 2) * ‖f x‖ ^ 2 := by
  simp only [remainder, liftField_derivative, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← sum_coordinate_sq (smoothField (x i))]
  rfl

private lemma potential_lower (x : Configuration 4) (hx : Function.Injective x)
    (hr : ∀ i, 9/5 < ‖x i‖) :
    -(13/10 : ℝ) ≤
      1/2 * (∑ i, (divergence smoothField (x i) - ‖smoothField (x i)‖ ^ 2)) -
      2 * (∑ i, 1 / ‖x i‖) +
      1/2 * (∑ i, ∑ j, if i ≠ j then 1 / ‖x i - x j‖ else 0) := by
  have hi (i : Fin 4) :
      -(1/5 : ℝ) ≤ 1/2 * (divergence smoothField (x i) - ‖smoothField (x i)‖ ^ 2) -
        2 * (1 / ‖x i‖) + pairCredit ‖x i‖ := by
    rw [smoothField_identity (hr i), mul_one_div]
    exact radial_lower (by linarith [hr i])
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hcount : (∑ _i : Fin 4, -(1/5 : ℝ)) = -(4/5 : ℝ) := by norm_num
  rw [hcount] at hs
  have hp := pair_split x hx
  rw [sum_pairs_half (fun i j => 1 / ‖x i - x j‖)
    (by intro i j; rw [norm_sub_rev])] at hp
  linarith only [hs, hp]

private lemma weighted_potential_lower (x : Configuration 4) (hx : Function.Injective x)
    (z : ℂ) (hz : (∃ i, ‖x i‖ ≤ 9/5) → z = 0) :
    -(13/10 : ℝ) * ‖z‖ ^ 2 ≤
      1/2 * (∑ i, (divergence smoothField (x i) - ‖smoothField (x i)‖ ^ 2)) * ‖z‖ ^ 2 -
      2 * (∑ i, ‖z‖ ^ 2 / ‖x i‖) +
      1/2 * (∑ i, ∑ j, if i ≠ j then ‖z‖ ^ 2 / ‖x i - x j‖ else 0) := by
  by_cases h : ∃ i, ‖x i‖ ≤ 9/5
  · simp [hz h]
  push Not at h
  have hp := mul_le_mul_of_nonneg_right (potential_lower x hx h) (sq_nonneg ‖z‖)
  rw [add_mul, sub_mul, mul_assoc 2, mul_assoc (1/2 : ℝ) (∑ i, ∑ j,
    if i ≠ j then 1 / ‖x i - x j‖ else 0)] at hp
  simpa only [Finset.sum_mul, ite_mul, zero_mul, div_mul_eq_mul_div, one_mul] using hp

private lemma density_lower (u : FormVector 4) (s : Spins 4)
    (hd : ∀ i a x, fderiv ℝ (u.value s) x (direction i a) = u.gradient s i a x)
    (hs : ∀ x, (∃ i, ‖x i‖ ≤ 9/5) → u.value s x = 0) :
    ∀ᵐ x, -(13/10 : ℝ) * ‖u.value s x‖ ^ 2 +
      1/2 * (∑ i, ∑ a, remainder (u.value s) i a x) ≤ quantumEnergyDensity 2 u s x := by
  filter_upwards [ae_injective] with x hx
  have hp := weighted_potential_lower x hx _ (hs x)
  simp_rw [remainder_sum, hd]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold quantumEnergyDensity
  linarith only [hp]

private lemma spin_lower (u : FormVector 4) (hu : SobolevFermion u) (s : Spins 4)
    (hf : ContDiff ℝ ∞ (u.value s)) (hc : HasCompactSupport (u.value s))
    (hd : ∀ i a x, fderiv ℝ (u.value s) x (direction i a) = u.gradient s i a x)
    (hs : ∀ x, (∃ i, ‖x i‖ ≤ 9/5) → u.value s x = 0) :
    -(13/10 : ℝ) * (∫ x, ‖u.value s x‖ ^ 2) ≤ ∫ x, quantumEnergyDensity 2 u s x := by
  have hi (i : Fin 4) := integrable_finsetSum Finset.univ fun a _ =>
    (remainder_integral hf hc i a).1
  have hj := integrable_finsetSum Finset.univ fun i _ => hi i
  have hm := (hu.1 s).norm.integrable_sq.const_mul (-(13/10 : ℝ))
  have ht := integral_mono_ae (hm.add (hj.const_mul (1/2 : ℝ)))
    (hu.quantumEnergyDensity_integrable 2 s) (density_lower u s hd hs)
  have hr : 0 ≤ ∫ x, ∑ i, ∑ a, remainder (u.value s) i a x := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_nonneg; intro i _
    rw [integral_finsetSum _ (fun a _ => (remainder_integral hf hc i a).1)]
    exact Finset.sum_nonneg fun a _ => (remainder_integral hf hc i a).2
  simp only [Pi.add_apply] at ht
  rw [integral_add hm (hj.const_mul (1/2 : ℝ)), integral_const_mul, integral_const_mul] at ht
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) hr)).trans ht

theorem smooth_form_lower (u : FormVector 4) (hu : SobolevFermion u)
    (hf : ∀ s, ContDiff ℝ ∞ (u.value s)) (hc : ∀ s, HasCompactSupport (u.value s))
    (hd : ∀ s i a x, fderiv ℝ (u.value s) x (direction i a) = u.gradient s i a x)
    (hs : ∀ s x, (∃ i, ‖x i‖ ≤ 9/5) → u.value s x = 0) :
    -(13/10 : ℝ) * formMass u ≤ formEnergy 2 u := by
  rw [formEnergy_eq_density hu, formMass, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => spin_lower u hu s (hf s) (hc s) (hd s) (hs s)

theorem radius_buffer {m : ℕ} (hm : 40 ≤ m) : mollifierRadius m < 1/20 := by
  have hh : (40 : ℝ) ≤ m := by exact_mod_cast hm
  unfold mollifierRadius
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem compact_form_lower {u : FormVector 4} (hu : SobolevFermion u)
    {R : ℝ} (hc : SupportedInBox u R)
    (hs : ∀ s, ∀ᵐ x, (∃ i, ‖x i‖ ≤ 37/20) → u.value s x = 0) :
    -(13/10 : ℝ) * formMass u ≤ formEnergy 2 u := by
  have hv (m : ℕ) := mollifyFermion_sobolev m hu hc
  have ht := mollifyFermion_strongH1 hu
  refine le_of_tendsto_of_tendsto ((ht.mass hv hu).const_mul _) (ht.energy hv hu 2) ?_
  filter_upwards [eventually_ge_atTop (40 : ℕ)] with m hm
  apply smooth_form_lower _ (hv m) (mollifyFermion_smooth m hu) (mollifyFermion_compact m hc)
    (mollifyFermion_derivative m hu)
  intro s x hx
  apply mollifyFermion_exterior (radius_buffer hm) hs s x
  simpa only [show (37/20 : ℝ) - 1/20 = 9/5 by norm_num] using hx

theorem form_lower {u : FormVector 4} (hu : SobolevFermion u)
    (hs : ∀ s, ∀ᵐ x, (∃ i, ‖x i‖ ≤ 37/20) → u.value s x = 0) :
    -(13/10 : ℝ) * formMass u ≤ formEnergy 2 u := by
  refine le_of_tendsto_of_tendsto ((truncateForm_mass_tendsto hu).const_mul _)
    (truncateForm_energy_tendsto hu 2) (Eventually.of_forall fun k => ?_)
  have hc : SupportedInBox (truncateForm k u) (2 * truncationRadius k) := by
    intro s
    filter_upwards with x hx
    obtain ⟨i,hi⟩ := hx
    exact truncateForm_support k u s x i hi.le
  apply compact_form_lower (hu.truncate k) hc
  intro s
  filter_upwards [hs s] with x hx h
  change ((truncationMultiplier 4 k).value x : ℂ) * u.value s x = 0
  rw [hx h, mul_zero]

end He4Exterior

theorem real_he4_exterior_form_lower (G : OAI.CoulombAtom.fermionGraph 4)
    (hsupp : ∀ s, ∀ᵐ x, (∃ i : Fin 4, ‖x i‖ ≤ (37/20 : ℝ)) →
      OAI.CoulombAtom.graphComponent s none G x = 0) :
    -(13/10 : ℝ) * ‖OAI.CoulombAtom.fermionGraphValue 4 G‖ ^ 2 ≤
      OAI.CoulombAtom.formEnergy 2 (OAI.CoulombAtom.graphFormVector G) := by
  have he : ‖fermionGraphValue 4 G‖ ^ 2 = formMass (graphFormVector G) := by
    rw [graphValue_norm_sq, formMass]
    exact Finset.sum_congr rfl (fun s _ => lp_norm_sq (graphComponent s none G))
  rw [he]
  exact He4Exterior.form_lower (graphFormVector_sobolev G) hsupp

end AtomicIonization.Unconditional
