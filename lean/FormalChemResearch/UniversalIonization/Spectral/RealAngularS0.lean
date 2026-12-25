module

public import FormalChemResearch.UniversalIonization.Spectral.RealAngularS0.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Filter Set OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
namespace Angular
section Coordinates
private theorem coords_jacobian (p : Triple) (hp : p ∈ box) :
    DifferentiableAt ℝ coords p ∧ |(fderiv ℝ coords p).det| = p.1^2 := by
  rcases p with ⟨r,t,φ⟩
  have ht : t ∈ Ioo (-1:ℝ) 1 := hp.2.1
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hs := Real.sqrt_pos.mpr ha
  have h := hasFDerivAt_id (𝕜 := ℝ) (r,t,φ)
  have hk := h.fst.mul (((h.snd.fst.pow 2).const_sub 1).sqrt ha.ne')
  have hd := (h.fst.mul h.snd.fst).prodMk ((hk.mul h.snd.snd.cos).prodMk (hk.mul h.snd.snd.sin))
  refine ⟨hd.differentiableAt, ?_⟩
  change |(fderiv ℝ (fun p : Triple => (p.1*p.2.1,
    p.1 * Real.sqrt (1-p.2.1^2) * Real.cos p.2.2,
    p.1 * Real.sqrt (1-p.2.1^2) * Real.sin p.2.2)) (r,t,φ)).det| = r^2
  erw [hd.fderiv,triple_det]
  apply (abs_eq (sq_nonneg r)).mpr
  right
  simp [ContinuousLinearMap.fst,ContinuousLinearMap.snd]
  field_simp
  linear_combination -r^2 * (Real.sin_sq_add_cos_sq φ) -
    r^2 * ((Real.sin φ)^2 + (Real.cos φ)^2) * Real.sq_sqrt ha.le

abbrev angles := Icc (-1:ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi
abbrev omegaVec := Function.uncurry unitVec

def polarPull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Space → E) (p : Triple) :=
  p.1^2 • g (p.1 • omegaVec p.2)

theorem polar_data {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space → E}
    (hg : Integrable g) :
    Integrable (polarPull g) ((volume.restrict (Ioi 0)).prod (volume.restrict angles)) ∧
    (∫ x, g x) = ∫ z, polarPull g z ∂((volume.restrict (Ioi 0)).prod (volume.restrict angles)) := by
  have : (volume : Measure Triple).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hm : MeasurableSet box :=
    measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have he : (volume.restrict (Ioi 0)).prod (volume.restrict angles) = volume.restrict box := by
    unfold box angles
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), ← Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (-1:ℝ)) (b := 1)),
      Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := -Real.pi) (b := Real.pi))]
  let f := g ∘ axis.symm
  have hf : Integrable f := axis_mp.symm.integrable_comp_of_integrable hg
  have hd (p : Triple) (hp : p ∈ box) :=
    (coords_jacobian p hp).1.hasFDerivAt.hasFDerivWithinAt (s := box)
  have hc : (fun p => |(fderiv ℝ coords p).det| • f (coords p)) =ᵐ[volume.restrict box]
      polarPull g := by
    filter_upwards [ae_restrict_mem hm] with p hp
    rw [(coords_jacobian p hp).2]
    rcases p with ⟨r,t,φ⟩
    simp only [polarPull, f, Function.comp_apply,coords_axis,omegaVec,Function.uncurry_apply_pair]
  rw [he]
  refine ⟨((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd
    coords_inj f).mp hf.integrableOn).congr hc, ?_⟩
  rw [← integral_congr_ae hc, ← integral_image_eq_integral_abs_det_fderiv_smul volume hm hd
    coords_inj f,setIntegral_congr_set coords_full,setIntegral_univ]
  exact (axis_mp.symm.integral_comp' g).symm

theorem polar_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space → E}
    (hg : Integrable g) :
    (∫ x, g x) = ∫ r in Ioi (0:ℝ), r^2 • ∫ z in angles, g (r • omegaVec z) := by
  rw [(polar_data hg).2,integral_prod _ (polar_data hg).1]
  simp only [polarPull,integral_smul]

end Coordinates

section Decomposition

abbrev Deriv3 := Space →L[ℝ] ℂ

structure Regular (f : Space → ℂ) (D : Space → Deriv3) : Prop where
  value : Continuous f
  compact : HasCompactSupport f
  derivative : Continuous D
  support : HasCompactSupport D
  line : ∀ x : Space, x ≠ 0 → ∀ i, HasLineDerivAt ℝ f (D x (spaceDirections i)) x (spaceDirections i)

variable {f g : Space → ℂ} {D F : Space → Deriv3}

theorem smooth_regular (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Regular f (fderiv ℝ f) :=
  ⟨hf.continuous,hc,hf.continuous_fderiv (by simp),hc.fderiv ℝ,
    fun x _ i => (hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _⟩

theorem Regular.sub (hf : Regular f D) (hg : Regular g F) : Regular (f - g) (D-F) :=
  ⟨hf.value.sub hg.value,hf.compact.sub hg.compact,hf.derivative.sub hg.derivative,
    hf.support.sub hg.support,fun x hx i => (hf.line x hx i).sub (hg.line x hx i)⟩

private theorem compNorm_compact {p : ℝ → ℂ} (hc : HasCompactSupport p) :
    HasCompactSupport (fun x : Space => p ‖x‖) := by
  obtain ⟨R,hR⟩ := hc.isCompact.bddAbove
  refine HasCompactSupport.intro (isCompact_closedBall 0 R) ?_
  intro x hx
  exact image_eq_zero_of_notMem_tsupport fun h =>
    hx (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hR h))

def radialGrad (p : ℝ → ℂ) (x : Space) : Deriv3 :=
  (innerSL ℝ x).smulRight (dslope (deriv p) 0 ‖x‖)

theorem radialGrad_apply {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (he : Function.Even p)
    {x : Space} (hx : x ≠ 0) (v : Space) :
    radialGrad p x v = (⟪x,v⟫_ℝ / ‖x‖) • deriv p ‖x‖ := by
  have hd := (hp.differentiable (by simp) 0).hasDerivAt
  have hz : deriv p 0 = 0 := by
    have h : HasDerivAt p ((-1:ℝ) • deriv p 0) 0 := by
      have hh := (hp.differentiable (by simp) _).hasDerivAt.scomp 0 (hasDerivAt_id' (0:ℝ)).neg
      rw [show (p ∘ (-(fun x : ℝ => x))) = p from funext he] at hh
      simpa only [Pi.neg_apply,neg_zero] using hh
    have h' := hd.unique h
    rw [neg_one_smul] at h'
    linear_combination (norm := module) (1/2:ℝ) • h'
  simp only [radialGrad,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    dslope_of_ne _ (norm_ne_zero_iff.mpr hx),slope_def_module,hz,sub_zero,
    smul_smul,div_eq_mul_inv]

theorem radial_regular {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (he : Function.Even p) : Regular (fun x : Space => p ‖x‖) (radialGrad p) := by
  have hd := (contDiff_infty_iff_deriv.mp hp).2
  have hds : Continuous (dslope (deriv p) 0) :=
    continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
      ⟨hd.continuous.continuousOn,hd.differentiable (by simp) 0⟩)
  refine ⟨hp.continuous.comp continuous_norm,compNorm_compact hc,?_,?_,?_⟩
  · unfold radialGrad
    fun_prop
  · refine HasCompactSupport.intro ((compNorm_compact hc.deriv).isCompact.insert 0) ?_
    intro x hx
    simp only [Set.mem_insert_iff,not_or] at hx
    ext v
    rw [radialGrad_apply hp he hx.1]
    have hz : deriv p ‖x‖ = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y : Space => deriv p ‖y‖) hx.2
    simp [hz]
  · intro x hx i
    rw [radialGrad_apply hp he hx]
    have hd' : DifferentiableAt ℝ (fun y : Space => p ‖y‖) x :=
      (hp.differentiable (by simp) _).comp x (differentiableAt_id.norm ℝ hx)
    have hh := hd'.hasFDerivAt.hasLineDerivAt (spaceDirections i)
    rw [← hd'.lineDeriv_eq_fderiv, line_radial hp hx] at hh
    simpa [spaceDirections,EuclideanSpace.inner_single_right] using hh

def energyDensity (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    (x : Space) (u : ℂ) (L : Deriv3) : ℝ :=
  (1/2) * (∑ i, betaKinetic β x i u (L (spaceDirections i))) - Z*β*(‖u‖^2 / ‖x‖) +
    S ‖x‖ * ‖u‖^2 - τ * ‖u‖^2

private theorem nuclear_integrable_space (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖^2 / ‖x‖) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hc.isCompact.isBounded
  let w := fun r : ℝ => if r ≤ R then r⁻¹ else 0
  have hi : Integrable (fun x : Space => w ‖x‖) := by
    rw [integrable_fun_norm_addHaar]
    norm_num [Space,smul_eq_mul]
    refine ((continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := R)).integrable_indicator
      measurableSet_Icc).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro r hr
    change 0 < r at hr
    by_cases h : r ≤ R
    · simp [indicator,w,h,hr.le]
      field_simp
    simp [indicator,w,h]
  have h : Integrable (fun x => w ‖x‖ * ‖f x‖^2) := by
    refine (hi.integrableOn.mul_continuousOn (hf.norm.pow 2).continuousOn hc.isCompact
      ).integrable_of_forall_notMem_eq_zero ?_
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  apply h.congr
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tsupport f
  · have hle : ‖x‖ ≤ R := by simpa using hR hx
    simp [w, hle, div_eq_mul_inv, mul_comm]
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem Regular.energy_integral (hg : Regular g D) (Z β : ℝ) {S : ℝ → ℝ}
    (hS : Continuous S) (τ : ℝ) :
    Integrable (fun x => energyDensity Z β S τ x (g x) (D x)) ∧
    (∫ x, energyDensity Z β S τ x (g x) (D x)) =
      qBetaScreened Z β S g - τ * ∫ x, ‖g x‖^2 := by
  have hv := hg.value
  have hd := hg.derivative
  have iK (i) : Integrable fun x => betaKinetic β x i (g x) (D x (spaceDirections i)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold betaKinetic
      fun_prop
    refine HasCompactSupport.intro hg.support.isCompact fun x hx => ?_
    simp [betaKinetic,image_eq_zero_of_notMem_tsupport hx]
  have iA : Integrable fun x => 1/2 * (∑ i, betaKinetic β x i (g x) (D x (spaceDirections i))) :=
    (integrable_finsetSum _ (fun i _ => iK i)).const_mul _
  have iV := (nuclear_integrable_space hv hg.compact).const_mul (Z*β)
  have iS : Integrable fun x => S ‖x‖ * ‖g x‖^2 := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    refine HasCompactSupport.intro hg.compact.isCompact fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  have iM := (hv.memLp_of_hasCompactSupport (μ := volume) (p := 2) hg.compact).norm.integrable_sq.const_mul τ
  refine ⟨((iA.sub iV).add iS).sub iM,?_⟩
  have e := integral_sub ((iA.sub iV).add iS) iM
  simp only [Pi.add_apply] at e
  rw [integral_add (iA.sub iV) iS] at e
  simp only [Pi.sub_apply] at e
  rw [integral_sub iA iV] at e
  unfold energyDensity qBetaScreened qBeta
  simp only [integral_const_mul] at e
  rw [e,integral_finsetSum _ (fun i _ => iK i)]
  have h0 : ∀ᵐ x : Space, x ≠ 0 := by rw [ae_iff]; simp
  have hi (i) :
      (∫ x, betaKinetic β x i (g x) (D x (spaceDirections i))) =
        ∫ x, betaKinetic β x i (g x) (lineDeriv ℝ g x (spaceDirections i)) := by
    refine integral_congr_ae (h0.mono fun x hx => ?_)
    simp only [(hg.line x hx i).lineDeriv]
  simp_rw [hi]

theorem Regular.mass_integrable (hg : Regular g D) :
    Integrable (fun x => ‖g x‖^2) :=
  (hg.value.memLp_of_hasCompactSupport hg.compact).norm.integrable_sq

private theorem sphereAvg_eq {f : Space → ℂ} (hf : Continuous f) (r : ℝ) :
    sphereAvg f r = (4*Real.pi)⁻¹ • ∫ z in angles, f (r • omegaVec z) := by
  unfold sphereAvg
  rw [sphereInt_eq (F := fun t φ => f (r • unitVec t φ)) (hf.comp (unitVec_cont.const_smul r))]
  rfl

theorem sphereAvg_deriv {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (sphereAvg f) r =
      (4*Real.pi)⁻¹ • ∫ z in angles, fderiv ℝ f (r • omegaVec z) (omegaVec z) := by
  let F := fun p : ℝ × Space => f (p.1 • p.2)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_fst.smul contDiff_snd)
  have h := integral_partial angle_compact (μ := volume)
    (g := fun _ => (1:ℂ)) (continuous_const.continuousOn.integrableOn_compact angle_compact)
    unitVec_cont hF r
  have hc : Continuous (fun z => firstPartial F (r,omegaVec z)) :=
    ((hF.continuous_fderiv (by simp)).clm_comp (continuous_const
      (y := ContinuousLinearMap.inl ℝ ℝ Space))).comp (continuous_const.prodMk unitVec_cont)
  have he (y : Space) : firstPartial F (r,y) 1 = fderiv ℝ f (r • y) y := by
    let L := fun t : ℝ => (t,y)
    have hd : HasDerivAt L (1,0) r := (hasDerivAt_id' r).prodMk (hasDerivAt_const _ _)
    have ht : HasDerivAt (fun t => t • y) y r := by simpa using (hasDerivAt_id' r).smul_const y
    exact (((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hd).unique
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r ht))
  simp only [one_smul] at h
  have h' := h.hasDerivAt
  rw [ContinuousLinearMap.integral_apply (hc.continuousOn.integrableOn_compact angle_compact)] at h'
  simp only [he] at h'
  rw [funext (sphereAvg_eq hf.continuous)]
  exact (h'.const_smul ((4*Real.pi)⁻¹)).deriv

private theorem area_eq : volume.real angles = 4 * Real.pi := by
  rw [Measure.volume_eq_prod,Measure.real,Measure.prod_prod,ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (by norm_num),max_eq_left (sub_pos.mpr lng_lt).le]
  ring

private lemma mean_deviation {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    (∫ z in angles, g z - (4*Real.pi)⁻¹ • (∫ w in angles, g w)) = 0 := by
  have hi : IntegrableOn g angles := hg.continuousOn.integrableOn_compact angle_compact
  have : IsFiniteMeasure (volume.restrict angles) := ⟨by simpa using angle_compact.measure_lt_top (μ := volume)⟩
  rw [integral_sub hi (integrable_const _),setIntegral_const,area_eq,smul_smul,
    mul_inv_cancel₀ (by positivity),one_smul,sub_self]

private theorem radialPart_ray {r : ℝ} (hr : 0 < r) (f : Space → ℂ) {z : ℝ × ℝ}
    (hz : z ∈ angles) : radialPart f (r • omegaVec z) = sphereAvg f r := by
  have hv : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  simp [radialPart,norm_smul,hv,abs_of_pos hr]

theorem angular_zero (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∫ z in angles, angPart f (r • omegaVec z)) = 0 := by
  refine Eq.trans ?_ (mean_deviation (g := fun z => f (r • omegaVec z))
    (hf.comp (unitVec_cont.const_smul r)))
  refine setIntegral_congr_fun (angle_compact.measurableSet) fun z hz => ?_
  rw [angPart,radialPart_ray hr f hz,sphereAvg_eq hf]

theorem ang_regular (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Regular (angPart f) (fderiv ℝ f - radialGrad (sphereAvg f)) :=
  (smooth_regular hf hc).sub (radial_regular (sphereAvg_smooth hf)
    (sphereAvg_compact hc) (sphereAvg_even f))

def meridian (t φ : ℝ) : Space :=
  !₂[Real.sqrt (1-t^2),-t * Real.cos φ,-t * Real.sin φ]

def parallelVec (φ : ℝ) : Space := !₂[0, -Real.sin φ, Real.cos φ]

theorem meridian_cont : Continuous (Function.uncurry meridian) := by
  unfold Function.uncurry meridian
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem parallelVec_cont : Continuous parallelVec := by
  unfold parallelVec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem frame_orth (t : ℝ) (φ : ℝ) :
    ⟪unitVec t φ,meridian t φ⟫_ℝ = 0 ∧ ⟪unitVec t φ,parallelVec φ⟫_ℝ = 0 := by
  simp [unitVec,meridian,parallelVec,PiLp.inner_apply,Fin.sum_univ_succ]
  constructor
  · linear_combination -t * Real.sqrt (1-t^2) * Real.sin_sq_add_cos_sq φ
  · ring

private theorem rotate_energy {u v : ℝ} (he : u^2 + v^2 = 1) (x y : ℂ) :
    ‖u • x + v • y‖^2 + ‖v • x - u • y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  linear_combination (‖x‖^2 + ‖y‖^2) * he

theorem frame_energy (L : Deriv3) {t : ℝ} (ht : t ∈ (Icc (-1 : ℝ) 1)) (φ : ℝ) :
    (∑ i, ‖L (spaceDirections i)‖^2) = ‖L (unitVec t φ)‖^2 +
      ‖L (meridian t φ)‖^2 + ‖L (parallelVec φ)‖^2 := by
  let x := spaceDirections 0
  let y := spaceDirections 1
  let z := spaceDirections 2
  let w := Real.cos φ • y + Real.sin φ • z
  let s := Real.sqrt (1-t^2)
  have ha : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  have he : t^2 + s^2 = 1 := by simp [s,Real.sq_sqrt ha]
  have hu : unitVec t φ = t • x + s • w := by
    ext j
    fin_cases j <;> simp [unitVec, x,y,z,w,s,spaceDirections]
  have hv : meridian t φ = s • x - t • w := by
    ext j
    fin_cases j <;> simp [meridian, x,y,z,w,s,spaceDirections]
  have hw : parallelVec φ = Real.cos φ • z - Real.sin φ • y := by
    ext j
    fin_cases j <;> simp [parallelVec, y,z,spaceDirections]
  rw [hu,hv,hw,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,
    map_smul,map_smul,rotate_energy he]
  have h := rotate_energy (Real.sin_sq_add_cos_sq φ) (L z) (L y)
  simp only [w,map_add,map_smul]
  rw [add_assoc,add_comm (Real.cos φ • L y), h]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [add_comm (‖L z‖^2)]
  rfl

private theorem energyDensity_eq (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    (x : Space) (u : ℂ) (L : Deriv3) :
    energyDensity Z β S τ x u L = 1/2 * ((β+‖x‖^2) * (∑ i, ‖L (spaceDirections i)‖^2) +
      2*⟪u,L x⟫_ℝ) - Z*β*(‖u‖^2/‖x‖) + S ‖x‖*‖u‖^2 - τ*‖u‖^2 := by
  have he : (∑ i, x i • spaceDirections i) = x := by
    ext j
    simp [spaceDirections,Pi.single_apply]
  have hi (y : ℂ) : (⟪u,y⟫_ℂ).re = ⟪u,y⟫_ℝ := (real_inner_eq_re_inner ℂ u y).symm
  have hh : ∑ i, x i * ⟪u,L (spaceDirections i)⟫_ℝ = ⟪u,L x⟫_ℝ := by
    simp_rw [← real_inner_smul_right, ← map_smul]
    rw [← inner_sum,← map_sum,he]
  simp only [energyDensity,betaKinetic,hi,Finset.sum_add_distrib,
    mul_assoc (2:ℝ),← Finset.mul_sum,hh]

private theorem radialGrad_ray {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (he : Function.Even p)
    {r : ℝ} (hr : 0 < r) {w : Space} (hw : ‖w‖ = 1) (v : Space) :
    radialGrad p (r • w) v = ⟪w,v⟫_ℝ • deriv p r := by
  have hn : ‖r • w‖ = r := by simp [norm_smul, hw,abs_of_pos hr]
  rw [radialGrad_apply hp he (norm_pos_iff.mp (hn.symm ▸ hr)),hn,real_inner_smul_left,
    mul_div_cancel_left₀ _ hr.ne']

private theorem radialGrad_radial {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (he : Function.Even p)
    {r : ℝ} (hr : 0 < r) {w : Space} (hw : ‖w‖ = 1) :
    radialGrad p (r • w) w = deriv p r := by
  rw [radialGrad_ray hp he hr hw,real_inner_self_eq_norm_sq,hw,one_pow,one_smul]

def angularGrad (f : Space → ℂ) := fderiv ℝ f - radialGrad (sphereAvg f)

private theorem angularGrad_zero (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r) :
    (∫ z in angles, angularGrad f (r • omegaVec z) (omegaVec z)) = 0 := by
  have hc : Continuous (fun z => fderiv ℝ f (r • omegaVec z) (omegaVec z)) :=
    ((hf.continuous_fderiv (by simp)).comp (unitVec_cont.const_smul r)).clm_apply unitVec_cont
  refine Eq.trans ?_ (mean_deviation hc)
  refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
  have hn : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  change fderiv ℝ f (r • omegaVec z) (omegaVec z) -
    radialGrad (sphereAvg f) (r • omegaVec z) (omegaVec z) = _
  rw [radialGrad_radial (sphereAvg_smooth hf) (sphereAvg_even f) hr hn,sphereAvg_deriv hf]

private theorem energy_cross (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (t φ : ℝ) (ht : t ∈ (Icc (-1 : ℝ) 1))
    {r : ℝ} (hr : 0 < r) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (he : Function.Even p)
    (u : ℂ) (L : Deriv3) :
    let w := unitVec t φ
    let x := r • w
    let P := radialGrad p x
    energyDensity Z β S τ x (p r + u) (P+L) =
      energyDensity Z β S τ x (p r) P + energyDensity Z β S τ x u L +
      ⟪r • deriv p r + (2*(S r-τ)-2*Z*β/r) • p r,u⟫_ℝ +
      ⟪(β+r^2) • deriv p r + r • p r,L w⟫_ℝ := by
  have hw := unitVec_norm ht φ
  have hn : ‖r • unitVec t φ‖ = r := by simp [norm_smul,hw,abs_of_pos hr]
  dsimp only
  have hE (M) := frame_energy M ht φ
  simp only [energyDensity_eq,hn,hE]
  simp only [add_apply,map_smul,
    radialGrad_radial hp he hr hw]
  rw [radialGrad_ray hp he hr hw (meridian t φ),radialGrad_ray hp he hr hw (parallelVec φ),
    (frame_orth t φ).1,(frame_orth t φ).2]
  simp only [zero_smul,zero_add,norm_zero,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,real_inner_comm u (deriv p r)]
  ring

private theorem integral_cross_zero {u : ℝ × ℝ → ℂ} (hu : Continuous u)
    (hz : (∫ z in angles, u z) = 0) (c : ℂ) :
    IntegrableOn (fun z => ⟪c,u z⟫_ℝ) angles ∧ (∫ z in angles, ⟪c,u z⟫_ℝ) = 0 := by
  have hi : IntegrableOn u angles := hu.continuousOn.integrableOn_compact angle_compact
  exact ⟨(innerSL ℝ c).integrable_comp hi,by rw [integral_inner hi,hz,inner_zero_right]⟩

private theorem shifted_orthogonal (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    (τ : ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    qBetaScreened Z β S f - τ * (∫ x, ‖f x‖^2) =
      (qBetaScreened Z β S (radialPart f) - τ * (∫ x, ‖radialPart f x‖^2)) +
      (qBetaScreened Z β S (angPart f) - τ * (∫ x, ‖angPart f x‖^2)) := by
  let p := sphereAvg f
  have hp := sphereAvg_smooth hf
  have he := sphereAvg_even f
  have hP : Regular (radialPart f) (radialGrad p) :=
    radial_regular hp (sphereAvg_compact hc) he
  have hA := ang_regular hf hc
  obtain ⟨iF,eF⟩ := (smooth_regular hf hc).energy_integral Z β hS τ
  obtain ⟨iA,eA⟩ := hA.energy_integral Z β hS τ
  obtain ⟨iP,eP⟩ := hP.energy_integral Z β hS τ
  rw [← eF,← eP,← eA,← sub_eq_zero, ← integral_add iP iA]
  have es := integral_sub iF (iP.add iA)
  simp only [Pi.add_apply] at es
  rw [← es]
  have ep := polar_integral (iF.sub' (iP.add iA))
  simp only [Pi.add_apply] at ep
  rw [ep]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  suffices hx : (∫ z in angles,
      energyDensity Z β S τ (r • omegaVec z) (f (r • omegaVec z)) (fderiv ℝ f (r • omegaVec z)) -
      (energyDensity Z β S τ (r • omegaVec z) (radialPart f (r • omegaVec z))
        (radialGrad p (r • omegaVec z)) +
      energyDensity Z β S τ (r • omegaVec z) (angPart f (r • omegaVec z))
        (angularGrad f (r • omegaVec z)))) = 0 by
    exact (congrArg ((r^2) • ·) hx).trans (smul_zero _)
  obtain ⟨h1,e1⟩ := integral_cross_zero (hA.value.comp (unitVec_cont.const_smul r))
    (angular_zero hf.continuous hr) (r • deriv p r + (2*(S r-τ)-2*Z*β/r) • p r)
  obtain ⟨h2,e2⟩ := integral_cross_zero
    ((hA.derivative.comp (unitVec_cont.const_smul r)).clm_apply unitVec_cont)
    (angularGrad_zero hf hr) ((β+r^2) • deriv p r + r • p r)
  refine Eq.trans ?_ ((integral_add h1 h2).trans (by rw [e1,e2,add_zero]))
  refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
  rcases z with ⟨t,φ⟩
  have H := energy_cross Z β S τ t φ hz.1 hr hp he (angPart f (r • unitVec t φ))
    (angularGrad f (r • unitVec t φ))
  have hval := radialPart_ray hr f hz
  have ev : sphereAvg f r + angPart f (r • unitVec t φ) = f (r • unitVec t φ) := by
    change sphereAvg f r + (f _ - radialPart f (r • omegaVec (t,φ))) = _
    rw [hval,add_sub_cancel]
  have eD : radialGrad (sphereAvg f) (r • unitVec t φ) +
      angularGrad f (r • unitVec t φ) = fderiv ℝ f (r • unitVec t φ) :=
    add_sub_cancel ..
  dsimp only at H
  rw [ev,eD] at H
  rw [hval]
  exact sub_eq_iff_eq_add.mpr (H.trans ((add_assoc ..).trans (add_comm ..)))

theorem qBetaScreened_orthogonal (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    qBetaScreened Z β S f = qBetaScreened Z β S (radialPart f) +
      qBetaScreened Z β S (angPart f) := by
  simpa using shifted_orthogonal Z β hS 0 hf hc

theorem mass_orthogonal (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖f x‖^2) = (∫ x, ‖radialPart f x‖^2) + ∫ x, ‖angPart f x‖^2 := by
  have h : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have H := shifted_orthogonal 0 1 h 1 hf hc
  rw [qBetaScreened_orthogonal 0 1 h hf hc] at H
  linarith

private lemma vec_deriv {x y z : ℝ → ℝ} {a b c t : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) (hz : HasDerivAt z c t) :
    HasDerivAt (fun s => (!₂[x s, y s, z s] : Space)) (!₂[a,b,c] : Space) t := by
  have h : HasDerivAt (fun s => ![x s,y s,z s]) ![a,b,c] t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t h

private lemma unitVec_dlat {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun u => unitVec u φ) ((Real.sqrt (1-t^2))⁻¹ • meridian t φ) t := by
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hs := Real.sqrt_pos.mpr ha
  have h := (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt ha.ne'
  convert! vec_deriv (hasDerivAt_id' t) (h.mul_const (Real.cos φ)) (h.mul_const (Real.sin φ)) using 1
  ext i
  fin_cases i <;> simp [meridian] <;> field_simp

private lemma unitVec_dlng (t φ : ℝ) :
    HasDerivAt (unitVec t) (Real.sqrt (1-t^2) • parallelVec φ) φ := by
  convert! vec_deriv (hasDerivAt_const φ t)
    ((Real.hasDerivAt_cos φ).const_mul (Real.sqrt (1-t^2)))
    ((Real.hasDerivAt_sin φ).const_mul (Real.sqrt (1-t^2))) using 1
  ext i
  fin_cases i <;> simp [parallelVec]

theorem t_poincare (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    let W := fun z => f (r • omegaVec z) - sphereAvg f r
    let D := fun z => fderiv ℝ f (r • omegaVec z)
    2 * (∫ z in angles, ‖W z‖^2) ≤
      (∫ z in angles, ‖r • D z (meridian z.1 z.2)‖^2) +
      ∫ z in angles, ‖r • D z (parallelVec z.2)‖^2 := by
  let F := fun t φ => f (r • unitVec t φ) - sphereAvg f r
  let B := fun t φ => r • fderiv ℝ f (r • unitVec t φ) (meridian t φ)
  let C := fun t φ => r • fderiv ℝ f (r • unitVec t φ) (parallelVec φ)
  have hF : Continuous (Function.uncurry F) :=
    (hf.continuous.comp (unitVec_cont.const_smul r)).sub continuous_const
  have hm := meridian_cont
  have hp := parallelVec_cont
  have hD := (hf.continuous_fderiv (by simp)).comp (unitVec_cont.const_smul r)
  have hB : Continuous (Function.uncurry B) := (hD.clm_apply hm).const_smul r
  have hC : Continuous (Function.uncurry C) := (hD.clm_apply (hp.comp continuous_snd)).const_smul r
  have hz : sphereInt F = 0 := by
    rw [sphereInt_eq hF]
    simp only [Function.uncurry,F,sphereAvg_eq hf.continuous]
    exact mean_deviation (hf.continuous.comp (unitVec_cont.const_smul r))
  have hper (t : ℝ) (_ : t ∈ (Icc (-1 : ℝ) 1)) : F t Real.pi = F t (-Real.pi) := by
    simp [F,unitVec]
  have ht (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (φ : ℝ) :
      HasDerivAt (fun u => F u φ) ((Real.sqrt (1-t^2))⁻¹ • B t φ) t := by
    have h := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((unitVec_dlat ht φ).const_smul r)).sub_const (sphereAvg f r)
    simpa only [F,B,Function.comp_apply,Pi.smul_apply,map_smul,smul_comm r (Real.sqrt _)⁻¹] using! h
  have hφ (t : ℝ) (_ : t ∈ (Icc (-1 : ℝ) 1)) (φ : ℝ) :
      HasDerivAt (F t) (Real.sqrt (1-t^2) • C t φ) φ := by
    have h := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt φ
      ((unitVec_dlng t φ).const_smul r)).sub_const (sphereAvg f r)
    simpa only [F,C,Function.comp_apply,Pi.smul_apply,map_smul,smul_comm r (Real.sqrt _)] using! h
  have h := sphere_poincare hF hB hC hz hper ht hφ
  rw [sphereInt_eq (F := fun t φ => ‖F t φ‖^2) (by exact hF.norm.pow 2),
    sphereInt_eq (F := fun t φ => ‖B t φ‖^2) (by exact hB.norm.pow 2),
    sphereInt_eq (F := fun t φ => ‖C t φ‖^2) (by exact hC.norm.pow 2)] at h
  exact h

def angularRay (f : Space → ℂ) (z : ℝ × ℝ) (r : ℝ) :=
  f (r • omegaVec z) - sphereAvg f r

lemma angularRay_smooth (hf : ContDiff ℝ ∞ f) (z : ℝ × ℝ) :
    ContDiff ℝ ∞ (angularRay f z) :=
  (hf.comp (contDiff_id.smul contDiff_const)).sub (sphereAvg_smooth hf)

lemma angularRay_bound (hc : HasCompactSupport f) :
    ∃ R : ℝ, ∀ z ∈ angles, ∀ r, R < |r| → angularRay f z r = 0 := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hc.isCompact.isBounded
  obtain ⟨S,hS⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (sphereAvg_compact hc).isCompact.isBounded
  refine ⟨max R S,fun z hz r hr => ?_⟩
  have hv : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  have h1 : r • omegaVec z ∉ tsupport f := by
    intro h
    exact (lt_of_le_of_lt (le_max_left _ _) hr).not_ge (by simpa [norm_smul,hv] using hR h)
  have h2 : r ∉ tsupport (sphereAvg f) := by
    intro h
    exact (lt_of_le_of_lt (le_max_right _ _) hr).not_ge (by simpa using hS h)
  simp [angularRay, image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2]

lemma angularRay_deriv (hf : ContDiff ℝ ∞ f) (z : ℝ × ℝ) (r : ℝ) :
    deriv (angularRay f z) r =
      fderiv ℝ f (r • omegaVec z) (omegaVec z) - deriv (sphereAvg f) r := by
  have hd : HasDerivAt (fun s : ℝ => s • omegaVec z) (omegaVec z) r := by
    simpa using (hasDerivAt_id' r).smul_const (omegaVec z)
  exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hd).sub
    (((sphereAvg_smooth hf).differentiable (by simp) r).hasDerivAt)).deriv

def channel (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ) (p : Triple) :=
  rayEnergy Z β S 1 τ (angularRay f p.2) p.1

private lemma channel_integrable (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (channel Z β S τ f) ((volume.restrict (Ioi 0)).prod (volume.restrict angles)) := by
  have hg : Continuous (channel Z β S τ f) := by
    have h := hf.continuous
    have hd := hf.continuous_fderiv (by simp)
    have ha := (sphereAvg_smooth hf).continuous
    have hb := (sphereAvg_smooth hf).continuous_deriv (by simp)
    have hw : Continuous omegaVec := unitVec_cont
    change Continuous (fun p => channel Z β S τ f p)
    simp only [channel,rayEnergy,rayKinetic,angularRay_deriv hf,angularRay]
    fun_prop
  obtain ⟨R,hR⟩ := angularRay_bound hc
  rw [Measure.prod_restrict]
  let K := Icc (-R) R ×ˢ angles
  have hK : IsCompact K := isCompact_Icc.prod angle_compact
  have hi : IntegrableOn (channel Z β S τ f) K (volume.prod volume) :=
    hg.continuousOn.integrableOn_compact hK
  refine hi.integrable_indicator hK.measurableSet |>.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod angle_compact.measurableSet)] with p hp
  by_cases h : p ∈ K
  · exact indicator_of_mem h _
  have hl : R < |p.1| := not_le.mp (fun hn => h ⟨abs_le.mp hn,hp.2⟩)
  have he : angularRay f p.2 =ᶠ[𝓝 p.1] fun _ => 0 :=
    ((continuous_abs.tendsto p.1).eventually (eventually_gt_nhds hl)).mono fun r hr =>
      hR p.2 hp.2 r hr
  simp [indicator_of_notMem h,channel,rayEnergy,rayKinetic,he.eq_of_nhds,he.deriv_eq]

def angularDensity (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ) (x : Space) :=
  energyDensity Z β S τ x (angPart f x) (angularGrad f x)

private lemma density_algebra {r : ℝ} (hr : 0 < r) (Z β S τ a b c d k : ℝ) :
    r^2 * (1/2*((β+r^2)*(b+c+d) + 2*(r*k)) - Z*β*(a/r) + S*a - τ*a) =
      1/2*(r^2*((β+r^2)*b + 2*r*k)) - Z*β*(r*a) + r^2*(S*a) - τ*(r^2*a) +
      1*(1+1)/2*(β+r^2)*a + (β+r^2)/2 * (r^2*c+r^2*d-2*a) := by
  field_simp
  ring

private theorem density_in_frame (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    {t r : ℝ} (hr : 0 < r) (ht : t ∈ (Icc (-1 : ℝ) 1)) (φ : ℝ) (p : ℝ → ℂ) (L : Deriv3)
    (hd : L (unitVec t φ) = deriv p r) :
    r^2 * energyDensity Z β S τ (r • unitVec t φ) (p r) L =
      rayEnergy Z β S 1 τ p r +
      ((β+r^2)/2) * ((‖r • L (meridian t φ)‖^2 + ‖r • L (parallelVec φ)‖^2) -
        2*‖p r‖^2) := by
  have hn : ‖r • unitVec t φ‖ = r := by simp [norm_smul,unitVec_norm ht,abs_of_pos hr]
  rw [energyDensity_eq,hn,frame_energy L ht φ,map_smul,hd,real_inner_smul_right]
  simp only [rayEnergy,rayKinetic,Nat.cast_one,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact density_algebra hr Z β (S r) τ _ _ _ _ _

theorem angularDensity_pointwise (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ} (hz : z ∈ angles) :
    let D := fderiv ℝ f (r • omegaVec z)
    polarPull (angularDensity Z β S τ f) (r,z) = channel Z β S τ f (r,z) +
      ((β+r^2)/2) * ((‖r • D (meridian z.1 z.2)‖^2 + ‖r • D (parallelVec z.2)‖^2) -
        2*‖angularRay f z r‖^2) := by
  let w := omegaVec z
  have hw : ‖w‖ = 1 := unitVec_norm hz.1 _
  have hp := sphereAvg_smooth hf
  have he := sphereAvg_even f
  have hv : angPart f (r • w) = angularRay f z r := by
    unfold angPart w
    rw [radialPart_ray hr f hz]
    rfl
  have hd : angularGrad f (r • w) w = deriv (angularRay f z) r := by
    rw [angularRay_deriv hf,angularGrad,Pi.sub_apply,sub_apply,radialGrad_radial hp he hr hw]
  have hT (v : Space) (h : ⟪w,v⟫_ℝ = 0) :
      angularGrad f (r • w) v = fderiv ℝ f (r • w) v := by
    rw [angularGrad,Pi.sub_apply,sub_apply,radialGrad_ray hp he hr hw,h,zero_smul,sub_zero]
  have H := density_in_frame Z β S τ hr hz.1 z.2 (angularRay f z) (angularGrad f (r • w)) hd
  rw [hT _ (frame_orth _ _).1, hT _ (frame_orth _ _).2] at H
  change r^2 * energyDensity Z β S τ (r • w) (angPart f (r • w)) (angularGrad f (r • w)) = _
  rw [hv]
  exact H
/-- The centrifugal contribution in the first nonconstant channel is paid for
by the two tangent derivatives, after integration at fixed radius. -/
theorem angular_lower {Z β : ℝ} (hβ : 0 < β) {S : ℝ → ℝ} (hS : Continuous S)
    {τ : ℝ} (h₁ : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 1 τ u)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    τ * (∫ x, ‖angPart f x‖^2) ≤ qBetaScreened Z β S (angPart f) := by
  let C := channel Z β S τ f
  obtain ⟨hI,he⟩ := (ang_regular hf hc).energy_integral Z β hS τ
  rw [← sub_nonneg, ← he, (polar_data hI).2]
  have hi := (polar_data hI).1
  have hC := channel_integrable Z β hS τ hf hc
  refine le_trans (b := ∫ p, C p ∂((volume.restrict (Ioi 0)).prod (volume.restrict angles))) ?_ ?_
  · rw [integral_prod_symm _ hC]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem angle_compact.measurableSet] with z hz
    have hcc : HasCompactSupport (angularRay f z) := by
      obtain ⟨R,hR⟩ := angularRay_bound hc
      refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) R) ?_
      intro r hr
      exact hR z hz r (not_le.mp fun h => hr (by simpa using h))
    have h := h₁ (rayTest hβ (angularRay f z) (angularRay_smooth hf z) hcc)
    rw [radialForm_eq_rayEnergy hβ Z hS] at h
    exact h
  rw [integral_prod _ hC,integral_prod _ hi]
  refine integral_mono_ae hC.integral_prod_left hi.integral_prod_left ?_
  filter_upwards [hC.prod_right_ae,ae_restrict_mem measurableSet_Ioi] with r hrC hr
  change 0 < r at hr
  let D := fun z => fderiv ℝ f (r • omegaVec z)
  let M := fun z : ℝ × ℝ => ‖r • D z (meridian z.1 z.2)‖^2
  let P := fun z : ℝ × ℝ => ‖r • D z (parallelVec z.2)‖^2
  let W := fun z => ‖angularRay f z r‖^2
  have hm := meridian_cont
  have hp := parallelVec_cont
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).comp (unitVec_cont.const_smul r)
  have iM : IntegrableOn M angles := (((hD.clm_apply hm).const_smul r).norm.pow 2).continuousOn.integrableOn_compact angle_compact
  have iP : IntegrableOn P angles := (((hD.clm_apply (hp.comp continuous_snd)).const_smul r).norm.pow 2).continuousOn.integrableOn_compact angle_compact
  have iW : IntegrableOn W angles := (((hf.continuous.comp (unitVec_cont.const_smul r)).sub
    continuous_const).norm.pow 2).continuousOn.integrableOn_compact angle_compact
  let V := fun z => (β+r^2)/2 * (M z + P z - 2 * W z)
  have iV : IntegrableOn V angles := ((iM.add iP).sub (iW.const_mul 2)).const_mul _
  have hn : 0 ≤ ∫ z in angles, V z := by
    have e := integral_sub (iM.add iP) (iW.const_mul 2)
    simp only [Pi.add_apply] at e
    unfold V
    rw [integral_const_mul,e,integral_add iM iP,integral_const_mul]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (t_poincare hf r))
  have h := (le_add_of_nonneg_right (a := ∫ z in angles, C (r,z)) hn).trans_eq
    (integral_add hrC iV).symm
  exact h.trans_eq (setIntegral_congr_fun angle_compact.measurableSet fun z hz =>
    (angularDensity_pointwise Z β S τ hf hr hz).symm)

end Decomposition
end Angular

export Angular (sphereAvg angPart sphereAvg_even sphereAvg_smooth sphereAvg_compact
  mass_orthogonal qBetaScreened_orthogonal radialTransform radial_identity sphere_poincare angular_lower)

end
end AtomicIonization.Unconditional
