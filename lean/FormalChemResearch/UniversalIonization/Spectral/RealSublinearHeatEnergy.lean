module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearSmear

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.SublinearCoulomb
open MeasureTheory Universal Real Set
noncomputable section
set_option maxHeartbeats 450000

def heatKernel (t : ℝ) (x y : Position) :=
  Real.sqrt ((1/(4*π*t))^3) * Real.exp (-((4*t)⁻¹)*‖y-x‖^2)

def heatMeasure (t : ℝ) (μ : Measure Position) (x : Position) :=
  ∫ y, heatKernel t x y ∂μ

def heat (t : ℝ) (F : Position → ℝ) (x : Position) :=
  ∫ y, heatKernel t x y * F y

def signedProfile (μ ν : Measure Position) (q : Param) :=
  weight q.1 * (profile μ q - profile ν q)^2

variable {μ ν : Measure Position}

theorem signed_representation [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : finite μ ν) :
    Integrable (signedProfile μ ν) τ ∧
    (∫ q, signedProfile μ ν q ∂τ) = 2 * D μ ν := by
  have hm : μ ≤ μ + ν := by intro s; rw [add_apply]; exact le_self_add
  have hn : ν ≤ μ + ν := by intro s; rw [add_apply]; exact le_add_self
  have get (ρ σ : Measure Position) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
      (hρ : ρ ≤ μ + ν) (hσ : σ ≤ μ + ν) :=
    represent ρ σ (ae_mono (Measure.prod_mono hρ hσ) h.1)
      (h.2.mono_measure (Measure.prod_mono hρ hσ))
  obtain ⟨aa,ha⟩ := get μ μ hm hm
  obtain ⟨bb,hb⟩ := get ν ν hn hn
  obtain ⟨ab,hc⟩ := get μ ν hm hn
  have he : signedProfile μ ν = fun q => pairing μ μ q + pairing ν ν q - 2*pairing μ ν q := by
    funext q
    unfold signedProfile pairing
    ring
  rw [he]
  refine ⟨(aa.add bb).sub (ab.const_mul 2),?_⟩
  rw [integral_sub (aa.fun_add bb) (ab.const_mul 2),integral_add aa bb,integral_const_mul,
    ← ha,← hb,← hc,D]
  ring

theorem weight_eq {s : ℝ} (hs : 0 < s) : weight s = 8*s/π^2 := by
  unfold weight
  rw [abs_of_pos hs,show (1/2-1:ℝ) = -(1/2) by norm_num,Real.rpow_neg hs.le,
    ← Real.sqrt_eq_rpow,show (3/2:ℝ) = 1/2 + 1 by norm_num,
    Real.rpow_add_one (by positivity),← Real.sqrt_eq_rpow,Real.sqrt_div (by positivity),
    Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num]
  have h₁ := Real.sqrt_pos.mpr hs
  have h₂ := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  nlinarith only [Real.sq_sqrt Real.pi_pos.le]

theorem heatMeasure_profile (μ : Measure Position) (t : ℝ) (x : Position) :
    heatMeasure t μ x = Real.sqrt ((1/(4*π*t))^3) * profile μ ((1/8)*t⁻¹,x) := by
  unfold heatMeasure heatKernel profile blob
  simp only [integral_const_mul]
  rw [show 2*((1:ℝ)/8*t⁻¹) = (4*t)⁻¹ by rw [mul_inv]; ring]

theorem heat_change {t : ℝ} (ht : 0 < t) (x : Position) :
    (heatMeasure t μ x - heatMeasure t ν x)^2 =
      (8*π)⁻¹ * (t⁻¹^2 * ((1/8) * signedProfile μ ν ((1/8)*t⁻¹,x))) := by
  rw [heatMeasure_profile,heatMeasure_profile,← mul_sub,mul_pow,
    Real.sq_sqrt (by positivity),signedProfile,weight_eq (by positivity)]
  field_simp
  ring

theorem heat_energy [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : finite μ ν) :
    (∫ t in Ioi (0:ℝ), ∫ x, (heatMeasure t μ x - heatMeasure t ν x)^2) = D μ ν / (4*π) := by
  obtain ⟨hi,he⟩ := signed_representation h
  unfold τ at hi he
  rw [integral_prod _ hi] at he
  let g (s : ℝ) := ∫ x, signedProfile μ ν (s,x)
  let f (s : ℝ) := (1/8) * g ((1/8)*s)
  have hf : (∫ t in Ioi (0:ℝ), f t) = 2 * D μ ν := by
    unfold f
    rw [integral_const_mul]
    have hh := integral_comp_mul_left_Ioi' g 0 (by norm_num : (0:ℝ) < 1/8)
    rw [mul_zero,smul_eq_mul] at hh
    exact hh.trans he
  have hx := integral_comp_rpow_Ioi f (by norm_num : (-1:ℝ) ≠ 0)
  rw [hf] at hx
  calc
    _ = (8*π)⁻¹ * ∫ t in Ioi (0:ℝ), (|(-1:ℝ)| * t^((-1:ℝ)-1)) • f (t^(-1:ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp_rw [heat_change (μ := μ) (ν := ν) (show 0 < t from ht),integral_const_mul]
      rw [Real.rpow_neg_one,show (-1:ℝ)-1 = -((2:ℕ):ℝ) by norm_num,
        Real.rpow_neg (le_of_lt ht),Real.rpow_natCast,inv_pow,abs_neg,abs_one,one_mul,smul_eq_mul]
    _ = _ := by rw [hx]; ring


open OAI.CoulombAtom Screening Filter
open scoped Topology ContDiff InnerProductSpace

def gauss (x : Position) (t : ℝ) (y : Position) := exp (-‖y-x‖^2 * t^2)
def dcoord (i : Fin 3) (F : Position → ℝ) (y : Position) :=
  fderiv ℝ F y (spaceDirections i)
def negLap (F : Position → ℝ) (y : Position) :=
  -(∑ i, dcoord i (dcoord i F) y)

theorem dcoord_smooth {F : Position → ℝ} (h : ContDiff ℝ ∞ F) (i) :
    ContDiff ℝ ∞ (dcoord i F) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

theorem dcoord_compact {F : Position → ℝ} (h : HasCompactSupport F) (i) :
    HasCompactSupport (dcoord i F) :=
  (h.fderiv ℝ).comp_left (g := fun A : Position →L[ℝ] ℝ => A (spaceDirections i)) rfl

theorem negLap_cont {F : Position → ℝ} (h : ContDiff ℝ ∞ F) : Continuous (negLap F) :=
  (continuous_finsetSum _ fun i _ => (dcoord_smooth (dcoord_smooth h i) i).continuous).neg

theorem negLap_compact {F : Position → ℝ} (h : HasCompactSupport F) : HasCompactSupport (negLap F) :=
  by
    have hc i := dcoord_compact (dcoord_compact h i) i
    unfold negLap
    simp only [Fin.sum_univ_three]
    exact (((hc 0).add (hc 1)).add (hc 2)).neg

theorem gauss_smooth (x : Position) (t : ℝ) : ContDiff ℝ ∞ (gauss x t) := by
  have ha : ContDiff ℝ ∞ (fun y : Position => y - x) := contDiff_id.sub contDiff_const
  exact ((ha.norm_sq ℝ).neg.mul (contDiff_const (c := t^2))).exp

theorem gauss_first (x : Position) (t : ℝ) (i) :
    dcoord i (gauss x t) = fun y => -2 * (y-x) i * t^2 * gauss x t y := by
  funext y
  have hh := (((((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq).neg).mul_const (t^2)).exp
  unfold dcoord gauss
  simp only [id_eq,Pi.neg_apply] at hh
  rw [hh.fderiv]
  simp [spaceDirections,EuclideanSpace.inner_single_right]
  ring

theorem gauss_second (x : Position) (t : ℝ) (i) (y) :
    dcoord i (dcoord i (gauss x t)) y =
      (-2*t^2 + 4*(y-x) i ^ 2*t^4) * gauss x t y := by
  let c := EuclideanSpace.proj i (𝕜 := ℝ) (ι := Fin 3)
  have h := (((c.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_mul
    (-2:ℝ)).mul_const (t^2)).mul (((gauss_smooth x t).differentiable (by simp)) y).hasFDerivAt
  have he := congrArg (fun A : Position →L[ℝ] ℝ => A (spaceDirections i)) h.fderiv
  have hg := congrFun (gauss_first x t i) y
  unfold dcoord at hg
  rw [gauss_first]
  unfold dcoord
  refine he.trans ?_
  simp only [add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,hg]
  simp [c,spaceDirections]
  ring

theorem gauss_derivative (x y : Position) (t : ℝ) :
    HasDerivAt (fun s => s^3 * gauss x s y) (negLap (gauss x t) y / 2) t := by
  have h := ((hasDerivAt_id' t).pow 3).mul
    ((((hasDerivAt_id' t).pow 2).const_mul (-‖y-x‖^2)).exp)
  convert h using 1
  · rfl
  simp only [Pi.pow_apply,negLap,gauss_second,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← EuclideanSpace.real_norm_sq_eq,gauss]
  push_cast
  ring

private theorem ibp {F G : Position → ℝ} (h : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (hg : ContDiff ℝ ∞ G) (i : Fin 3) :
    (∫ y, F y * dcoord i G y) = -(∫ y, dcoord i F y * G y) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((dcoord_smooth h i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      ((dcoord_compact hc i).mul_right)
  · exact (h.continuous.mul (dcoord_smooth hg i).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  · exact (h.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  · exact fun y _ => h.differentiable (by simp) y
  exact fun y _ => hg.differentiable (by simp) y

theorem laplace_pair {F G : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hg : ContDiff ℝ ∞ G) :
    (∫ y, F y * negLap G y) = ∑ i, ∫ y, dcoord i F y * dcoord i G y := by
  have hi (i) : Integrable (fun y => F y * dcoord i (dcoord i G) y) :=
    (h.continuous.mul (dcoord_smooth (dcoord_smooth hg i) i).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  simp only [negLap,mul_neg,Finset.mul_sum]
  rw [integral_neg,integral_finsetSum _ (fun i _ => hi i),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.mpr (ibp h hc (dcoord_smooth hg i) i)

theorem laplace_swap {F G : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hg : ContDiff ℝ ∞ G) :
    (∫ y, F y * negLap G y) = ∫ y, negLap F y * G y := by
  rw [laplace_pair h hc hg]
  have hi (i) : Integrable (fun y => dcoord i (dcoord i F) y * G y) :=
    ((dcoord_smooth (dcoord_smooth h i) i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (dcoord_compact (dcoord_compact hc i) i).mul_right
  simp only [negLap,neg_mul,Finset.sum_mul]
  rw [integral_neg,integral_finsetSum _ (fun i _ => hi i),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ibp (dcoord_smooth h i) (dcoord_compact hc i) hg i


def gaussianMean (x : Position) (F : Position → ℝ) (t : ℝ) :=
  ∫ y, F y * (t^3 * gauss x t y)

theorem mean_derivative {F : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (x : Position) (t : ℝ) :
    HasDerivAt (gaussianMean x F) ((∫ y, negLap F y * gauss x t y) / 2) t := by
  let k := fun (s : ℝ) y => F y * (s^3 * gauss x s y)
  let q := fun (s : ℝ) y => F y * (negLap (gauss x s) y / 2)
  have hq : Continuous (fun z : ℝ × Position => negLap (gauss x z.1) z.2 / 2) := by
    simp only [negLap,gauss_second,gauss]
    fun_prop
  have hq' (s : ℝ) : Continuous (q s) := by
    unfold q
    exact h.continuous.mul ((negLap_cont (gauss_smooth x s)).div_const 2)
  have hk (s) : Continuous (k s) :=
    h.continuous.mul (continuous_const.mul (gauss_smooth x s).continuous)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t 1).prod hc.isCompact).exists_bound_of_continuousOn
    hq.continuousOn
  have hd (y : Position) (s : ℝ) (hs : s ∈ Metric.closedBall t 1) :
      ‖q s y‖ ≤ ‖F y‖ * B := by
    by_cases hy : y ∈ tsupport F
    · unfold q
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB (s,y) ⟨hs,hy⟩) (norm_nonneg _)
    simp [q,image_eq_zero_of_notMem_tsupport hy]
  have hd' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Position)) (F := k) (F' := q) (Metric.closedBall_mem_nhds t (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun s => (hk s).aestronglyMeasurable)
    ((hk t).integrable_of_hasCompactSupport hc.mul_right) (hq' t).aestronglyMeasurable
    (ae_of_all _ hd) ((h.continuous.integrable_of_hasCompactSupport hc).norm.mul_const B)
    (ae_of_all _ fun y s _ => (gauss_derivative x y s).const_mul (F y))).2
  rw [← laplace_swap h hc (gauss_smooth x t),← integral_div]
  unfold gaussianMean
  simpa only [q,k,mul_div_assoc] using! hd'

theorem mean_limit {F : Position → ℝ} (h : Continuous F) (hc : HasCompactSupport F)
    (x : Position) :
    Tendsto (gaussianMean x F) atTop (𝓝 (F x * π^((3:ℝ)/2))) := by
  let w := fun y : Position => exp (-(1:ℝ)*‖y‖^2)
  have hw : (∫ y, w y) = π^((3:ℝ)/2) := by
    unfold w
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
    simp [Position]
  have hi := nonzeroIntegrable (show 0 < ∫ y, w y by rw [hw]; positivity)
  let f := fun (t : ℝ) (y : Position) => F (t⁻¹ • y + x) * w y
  have he (t : ℝ) (ht : 0 < t) : gaussianMean x F t = ∫ y, f t y := by
    let g (z : Position) := F (z+x) * gauss x t (z+x)
    have hg : (fun y => g (t⁻¹ • y)) = f t := by
      funext y
      simp only [g,f,gauss,w,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht)]
      congr 2
      field_simp
    rw [← hg,Measure.integral_comp_inv_smul_of_nonneg volume g ht.le]
    simp only [g,Position,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul]
    rw [integral_add_right_eq_self (μ := volume) (fun z => F z * gauss x t z) x]
    unfold gaussianMean
    simp only [mul_left_comm (F _) (t^3),integral_const_mul]
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous h
  rw [← hw,← integral_const_mul]
  refine Tendsto.congr' (EventuallyEq.symm ((eventually_gt_atTop 0).mono fun t ht => he t ht)) ?_
  apply tendsto_integral_filter_of_dominated_convergence (F := f) (fun y => B * ‖w y‖)
  · exact Eventually.of_forall fun t =>
      (show Continuous (f t) by unfold f w; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun y => by
      unfold f
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · exact hi.norm.const_mul _
  refine ae_of_all _ fun y => ?_
  have ht : Tendsto (fun t : ℝ => t⁻¹ • y + x) atTop (𝓝 x) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const y).add_const x
  exact (h.continuousAt.tendsto.comp ht).mul_const _

theorem inv_ball_int : Integrable
    ((Metric.ball (0:Position) 1).indicator (fun z => 1 / ‖z‖)) := by
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := 1)
    (by simp [Position]) (by norm_num [Position]) ?_ (by apply Measurable.aestronglyMeasurable; fun_prop)
  exact ae_of_all _ fun x => by simp [Real.rpow_neg_one,one_div]

def nearInv (z : Position) : ℝ := (Metric.ball (0:Position) 1).indicator (fun y => 1 / ‖y‖) z

theorem nearInv_nonneg (z : Position) : 0 ≤ nearInv z := by
  unfold nearInv Set.indicator
  split <;> positivity

theorem inv_estimate (z : Position) : 1 / ‖z‖ ≤ nearInv z + 1 := by
  by_cases h : ‖z‖ < 1
  · rw [nearInv,Set.indicator_of_mem (mem_ball_zero_iff.mpr h)]
    linarith
  exact (one_div_le_one_div_of_le zero_lt_one (le_of_not_gt h)).trans
    (by simpa using nearInv_nonneg z)

theorem inv_integrable {g : Position → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (x : Position) : Integrable (fun y => g y * (1 / ‖y-x‖)) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hg
  have hi : Integrable (fun y => nearInv (y-x)) :=
    (measurePreserving_sub_right volume x).integrable_comp_of_integrable inv_ball_int
  refine ((hi.const_mul B).add (hg.integrable_of_hasCompactSupport hc).norm).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun y => ?_)
  simp only [Pi.add_apply,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ‖y-x‖)]
  exact (mul_le_mul_of_nonneg_left (inv_estimate (y-x)) (norm_nonneg _)).trans (by
    rw [mul_add,mul_one]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (hB y) (nearInv_nonneg _)) _)


theorem gauss_Ioi (x : Position) {y : Position} (_hy : y ≠ x) :
    (∫ t in Ioi (0:ℝ), gauss x t y) = √π / 2 * (1 / ‖y-x‖) := by
  unfold gauss
  rw [integral_gaussian_Ioi,Real.sqrt_div Real.pi_pos.le,
    Real.sqrt_sq (norm_nonneg _)]
  ring

theorem gauss_Fubini {g : Position → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (x : Position) :
    IntegrableOn (fun t => ∫ y, g y * gauss x t y) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), ∫ y, g y * gauss x t y) =
      √π / 2 * ∫ y, g y * (1 / ‖y-x‖) := by
  let f := fun y t => g y * gauss x t y
  have hi : Integrable (Function.uncurry f)
      ((volume : Measure Position).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff (by unfold Function.uncurry f gauss; fun_prop)).mpr ⟨?_,?_⟩
    · filter_upwards [volume.ae_ne x] with y hy
      have hr := norm_sub_pos_iff.mpr hy
      have hI : Integrable (fun t => gauss x t y) (volume.restrict (Ioi 0)) :=
        nonzeroIntegrable (by rw [gauss_Ioi x hy]; positivity)
      exact hI.const_mul (g y)
    refine ((inv_integrable hg.norm hc.norm x).const_mul (√π / 2)).congr ?_
    filter_upwards [volume.ae_ne x] with y hy
    have hp t : 0 ≤ gauss x t y := (Real.exp_pos _).le
    simp only [Function.uncurry_apply_pair,f,norm_mul,Real.norm_of_nonneg (hp _),
      integral_const_mul,gauss_Ioi x hy]
    ring
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ t in Ioi (0:ℝ), ∫ y, f y t) = _
  rw [← integral_integral_swap hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne x] with y hy
  simp only [f,integral_const_mul,gauss_Ioi x hy]
  ring

theorem newton_inverse {F : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (x : Position) :
    (∫ y, negLap F y * (1 / ‖y-x‖)) = 4 * π * F x := by
  obtain ⟨hi,he⟩ := gauss_Fubini (negLap_cont h) (negLap_compact hc) x
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => mean_derivative h hc x t) (hi.div_const 2) (mean_limit h.continuous hc x)
  have h0 : gaussianMean x F 0 = 0 := by simp [gaussianMean]
  rw [integral_div,he,h0,sub_zero,show (3:ℝ)/2 = 1/2+1 by norm_num,
    Real.rpow_add_one Real.pi_pos.ne',← Real.sqrt_eq_rpow] at ht
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'
  linarith only [ht]

theorem grad_sq (F : Position → ℝ) (x : Position) :
    ∑ i, dcoord i F x ^ 2 = ‖fderiv ℝ F x‖^2 := by
  let v := (InnerProductSpace.toDual ℝ Position).symm (fderiv ℝ F x)
  have hv : (InnerProductSpace.toDual ℝ Position) v = fderiv ℝ F x :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have he i : dcoord i F x = v i := by
    rw [dcoord,← hv,InnerProductSpace.toDual_apply_apply,
      spaceDirections,EuclideanSpace.inner_single_right]
    simp
  simp_rw [he]
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact congrArg (· ^ 2) ((InnerProductSpace.toDual ℝ Position).symm.norm_map _)

theorem green_energy {F : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    (∫ y, F y * negLap F y) = ∫ y, ‖fderiv ℝ F y‖^2 := by
  rw [laplace_pair h hc h]
  have hi i : Integrable (fun y => dcoord i F y * dcoord i F y) :=
    ((dcoord_smooth h i).continuous.mul (dcoord_smooth h i).continuous).integrable_of_hasCompactSupport
      (dcoord_compact hc i).mul_right
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact integral_congr_ae (ae_of_all _ fun y => by simpa only [sq] using grad_sq F y)


def source (g : Position → ℝ) : Measure Position := volume.withDensity fun x => ENNReal.ofReal (g x)
def posPart (g : Position → ℝ) (x : Position) := max (g x) 0
def negPart (g : Position → ℝ) (x : Position) := max (-g x) 0

theorem source_apply {g : Position → ℝ} (h : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (f : Position → ℝ) :
    (∫ y, f y ∂source g) = ∫ y, g y * f y := by
  rw [source,integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

theorem source_int {g : Position → ℝ} (h : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (f : Position → ℝ) :
    Integrable f (source g) ↔ Integrable (fun y => g y * f y) := by
  rw [source,integrable_withDensity_iff_integrable_smul' h.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

theorem source_finite {g : Position → ℝ} (h : Continuous g) (hc : HasCompactSupport g)
    (hn : ∀ x, 0 ≤ g x) : IsFiniteMeasure (source g) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  rw [source_int h hn]
  simpa only [mul_one] using h.integrable_of_hasCompactSupport hc

theorem source_bound {g : Position → ℝ} (h : Continuous g) (hc : HasCompactSupport g)
    (hn : ∀ x, 0 ≤ g x) : ∃ C, BoundedPotential (source g) C := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous h
  have ha : source g ≪ volume := withDensity_absolutelyContinuous _ _
  refine ⟨B * (∫ z, nearInv z) + ∫ y, g y, fun x => ha.ae_le (volume.ae_ne x),
    fun x => (source_int h hn _).mpr (inv_integrable h hc x),fun x => ?_⟩
  have hi : Integrable (fun y => nearInv (y-x)) :=
    (measurePreserving_sub_right volume x).integrable_comp_of_integrable inv_ball_int
  rw [potential,source_apply h hn,← integral_sub_right_eq_self (μ := volume) nearInv x,
    ← integral_const_mul,← integral_add (hi.const_mul B) (h.integrable_of_hasCompactSupport hc)]
  refine integral_mono (inv_integrable h hc x)
    ((hi.const_mul B).fun_add (h.integrable_of_hasCompactSupport hc)) fun y => ?_
  apply (mul_le_mul_of_nonneg_left (inv_estimate (y-x)) (hn y)).trans
  rw [mul_add,mul_one]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hB y)) (nearInv_nonneg _)) _

theorem parts {g : Position → ℝ} (h : Continuous g) (hc : HasCompactSupport g) :
    Continuous (posPart g) ∧ Continuous (negPart g) ∧ HasCompactSupport (posPart g) ∧
      HasCompactSupport (negPart g) := by
  refine ⟨h.max continuous_const,h.neg.max continuous_const,
    hc.comp_left (g := fun x : ℝ => max x 0) (by simp),
    hc.comp_left (g := fun x : ℝ => max (-x) 0) (by simp)⟩

theorem pos_nn (g : Position → ℝ) (x) : 0 ≤ posPart g x := le_max_right _ _
theorem neg_nn (g : Position → ℝ) (x) : 0 ≤ negPart g x := le_max_right _ _

theorem source_sub {g : Position → ℝ} (h : Continuous g) (hc : HasCompactSupport g)
    {f : Position → ℝ} (hp : Integrable f (source (posPart g)))
    (hn : Integrable f (source (negPart g))) :
    (∫ y, f y ∂source (posPart g)) - (∫ y, f y ∂source (negPart g)) =
      ∫ y, g y * f y := by
  obtain ⟨h₁,h₂,_⟩ := parts h hc
  rw [source_apply h₁ (pos_nn g),source_apply h₂ (neg_nn g),← integral_sub
    ((source_int h₁ (pos_nn g) _).mp hp) ((source_int h₂ (neg_nn g) _).mp hn)]
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only
    rw [← sub_mul,show posPart g y - negPart g y = g y by unfold posPart negPart; grind])

theorem potential_lap {F : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (x : Position) :
    potential (source (posPart (negLap F))) x - potential (source (negPart (negLap F))) x =
      4*π*F x := by
  have hg := negLap_cont h
  have hk := negLap_compact hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parts hg hk
  obtain ⟨_,hp⟩ := source_bound h₁ h₃ (pos_nn _)
  obtain ⟨_,hn⟩ := source_bound h₂ h₄ (neg_nn _)
  exact (source_sub hg hk (hp.integrable x) (hn.integrable x)).trans (newton_inverse h hc x)

theorem source_energy {F : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    D (source (posPart (negLap F))) (source (negPart (negLap F))) =
      2*π*(∫ y, ‖fderiv ℝ F y‖^2) := by
  let g := negLap F
  let μ := source (posPart g)
  let ν := source (negPart g)
  have hg := negLap_cont h
  have hk := negLap_compact hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parts hg hk
  have : IsFiniteMeasure μ := source_finite h₁ h₃ (pos_nn _)
  have : IsFiniteMeasure ν := source_finite h₂ h₄ (neg_nn _)
  obtain ⟨A,hp⟩ := source_bound h₁ h₃ (pos_nn _)
  obtain ⟨B,hn⟩ := source_bound h₂ h₄ (neg_nn _)
  have e (ρ : Measure Position) [IsFiniteMeasure ρ] :
      cross ρ μ - cross ρ ν = 4*π * ∫ x, F x ∂ρ := by
    rw [cross_potential hp,cross_potential hn,← integral_sub (potential_integrable hp)
      (potential_integrable hn),← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (potential_lap h hc))
  have ht : (∫ y, F y ∂μ) - (∫ y, F y ∂ν) = ∫ y, ‖fderiv ℝ F y‖^2 := by
    rw [source_sub hg hk (h.continuous.integrable_of_hasCompactSupport hc)
      (h.continuous.integrable_of_hasCompactSupport hc),← green_energy h hc]
    simp only [mul_comm]
  change (cross μ μ + cross ν ν - 2*cross μ ν)/2 = _
  rw [← ht]
  linarith only [e μ,e ν,cross_symm μ ν]


theorem heatKernel_int (t : ℝ) (ht : 0 < t) (x : Position) {ρ : Measure Position}
    [IsFiniteMeasure ρ] : Integrable (heatKernel t x) ρ := by
  refine (integrable_const (Real.sqrt ((1/(4*π*t))^3))).mono'
    (by unfold heatKernel; fun_prop) (ae_of_all _ fun y => ?_)
  rw [heatKernel,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (sq_nonneg _)))

theorem heat_laplacian_energy {F : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    (∫ t in Ioi (0:ℝ), ∫ x, (heat t (negLap F) x)^2) = (∫ x, ‖fderiv ℝ F x‖^2)/2 := by
  have hg := negLap_cont h
  have hk := negLap_compact hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parts hg hk
  have := source_finite h₁ h₃ (pos_nn _)
  have := source_finite h₂ h₄ (neg_nn _)
  obtain ⟨_,hp⟩ := source_bound h₁ h₃ (pos_nn _)
  obtain ⟨_,hn⟩ := source_bound h₂ h₄ (neg_nn _)
  have he := heat_energy (hp.finite hn)
  rw [source_energy h hc] at he
  refine Eq.trans ?_ (he.trans (by field_simp; ring))
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => integral_congr_ae
    (ae_of_all _ fun x => ?_)
  dsimp only
  unfold heatMeasure heat
  rw [source_sub hg hk (heatKernel_int t ht x) (heatKernel_int t ht x)]
  simp only [mul_comm]


open scoped Convolution

theorem heat_dcoord {F : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (i : Fin 3) (t : ℝ) : dcoord i (heat t F) = heat t (dcoord i F) := by
  let k := fun z : Position => heatKernel t 0 z
  have hk : LocallyIntegrable k volume := (show Continuous k by unfold k heatKernel; fun_prop).locallyIntegrable
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have he (g : Position → ℝ) : heat t g = g ⋆[L] k := by
    funext x
    rw [heat,convolution_def]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp [L,k,heatKernel,norm_sub_rev x y,mul_comm])
  funext x
  have hid : Integrable (fun y => (L.precompL Position) (fderiv ℝ F (x-y)) (k y)) :=
    ((hc.fderiv ℝ).convolutionExists_left (L.precompL Position)
      (h.continuous_fderiv (by simp)) hk x).integrable_swap
  rw [dcoord,he,he,(hc.hasFDerivAt_convolution_left L (h.of_le (by simp)) hk x).fderiv,
    convolution_eq_swap,ContinuousLinearMap.integral_apply hid,convolution_eq_swap]
  rfl

theorem heat_negLap {F : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (t : ℝ) : negLap (heat t F) = heat t (negLap F) := by
  funext x
  have hi (i) : Integrable (fun y => heatKernel t x y * dcoord i (dcoord i F) y) :=
    ((show Continuous (heatKernel t x) by unfold heatKernel; fun_prop).mul
      (dcoord_smooth (dcoord_smooth h i) i).continuous).integrable_of_hasCompactSupport
        (dcoord_compact (dcoord_compact hc i) i).mul_left
  unfold negLap
  simp_rw [heat_dcoord h hc,heat_dcoord (dcoord_smooth h _) (dcoord_compact hc _)]
  simp only [heat,mul_neg,Finset.mul_sum,integral_neg,integral_finsetSum _ (fun i _ => hi i)]

theorem heat_gradient_energy {F : Position → ℝ} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    (∫ t in Ioi (0:ℝ), ∫ x, (negLap (heat t F) x)^2) ≤ (∫ x, ‖fderiv ℝ F x‖^2)/2 := by
  simp_rw [heat_negLap h hc]
  exact (heat_laplacian_energy h hc).le

theorem heatKernel_mass {t : ℝ} (ht : 0 < t) (x : Position) :
    (∫ y, heatKernel t x y) = 1 := by
  unfold heatKernel
  rw [integral_const_mul,
    integral_sub_right_eq_self (μ := volume)
      (fun z : Position => exp (-((4*t)⁻¹)*‖z‖^2)) x,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [Position,finrank_euclideanSpace,Fintype.card_fin,Nat.cast_ofNat]
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity),
    show ((3 : ℕ) : ℝ) * (1/2) = 3/2 by norm_num,
    ← Real.mul_rpow (by positivity) (by positivity),
    show 1/(4*π*t) * (π/(4*t)⁻¹) = 1 by field_simp,
    Real.one_rpow]

theorem heatKernel_semigroup {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : Position) :
    (∫ z, heatKernel t x z * heatKernel s z y) = heatKernel (t+s) x y := by
  let c := (s/(t+s)) • x + (t/(t+s)) • y
  let r := t*s/(t+s)
  have hr : 0 < r := by unfold r; positivity
  have hn : √((1/(4*π*t))^3) * √((1/(4*π*s))^3) =
      √((1/(4*π*(t+s)))^3) * √((1/(4*π*r))^3) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity),
      ← mul_pow,← mul_pow]
    unfold r
    congr 2
    field_simp
  have he (z : Position) :
      -((4*t)⁻¹)*‖z-x‖^2 + -((4*s)⁻¹)*‖y-z‖^2 =
      -((4*(t+s))⁻¹)*‖y-x‖^2 + -((4*r)⁻¹)*‖z-c‖^2 := by
    unfold c r
    simp only [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,inner_add_right,real_inner_smul_right,real_inner_smul_left,
      real_inner_comm y x,real_inner_comm y z]
    field_simp
    ring
  have eq (z : Position) :
      heatKernel t x z * heatKernel s z y = heatKernel (t+s) x y * heatKernel r c z := by
    unfold heatKernel
    rw [mul_mul_mul_comm,← Real.exp_add,he,hn,Real.exp_add,mul_mul_mul_comm]
  simp_rw [eq]
  rw [integral_const_mul,heatKernel_mass hr,mul_one]

end
end AtomicIonization.Unconditional.SublinearCoulomb
