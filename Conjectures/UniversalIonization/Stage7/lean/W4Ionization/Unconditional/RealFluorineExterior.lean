import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealAngularP1
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealExteriorIMS
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.SecondPeriod.FluorineExteriorBridge

namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace Fluorine
open SecondPeriod.FluorineExterior
set_option maxHeartbeats 1400000

section Dilation
variable {N : ℕ} {u : FormVector N} {c : ℝ}

/-- Move the inner boundary out before smoothing. -/
def dilateForm (c : ℝ) (u : FormVector N) : FormVector N where
  value s x := u.value s (c⁻¹ • x)
  gradient s i a x := c⁻¹ • u.gradient s i a (c⁻¹ • x)

private lemma dilate_mem {f : Configuration N → ℂ} (hf : MemLp f 2) (hc : 0 < c) :
    MemLp (fun x => f (c⁻¹ • x)) 2 := by
  have h := Measure.quasiMeasurePreserving_smul (volume : Measure (Configuration N))
    (inv_ne_zero hc.ne')
  exact (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving h)).mpr
    (hf.norm.integrable_sq.comp_smul (inv_ne_zero hc.ne'))

private lemma dilate_weak {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    {f g : X → ℂ} {v : X}
    (h : IsWeakDerivative v f g) (hc : 0 < c) :
    IsWeakDerivative v (fun x => f (c⁻¹ • x)) (fun x => c⁻¹ • g (c⁻¹ • x)) := by
  intro φ hφ hK
  let L := c • ContinuousLinearMap.id ℝ X
  have hs : ContDiff ℝ ∞ (φ ∘ L) := hφ.comp L.contDiff
  have hd (x : X) :
      lineDeriv ℝ (φ ∘ L) x v = c * lineDeriv ℝ φ (c • x) v := by
    rw [(hs.differentiable (by simp) x).lineDeriv_eq_fderiv,
      (hφ.differentiable (by simp) _).lineDeriv_eq_fderiv,
      fderiv_comp x (hφ.differentiable (by simp) _) L.differentiableAt,
      L.fderiv, ContinuousLinearMap.comp_apply]
    exact map_smul (fderiv ℝ φ (c • x)) c v
  have he := h (φ ∘ L) hs (hK.comp_smul hc.ne')
  have hm (z w : ℂ) : z * ((c : ℂ) * w) = (c : ℂ) * (z * w) := mul_left_comm ..
  simp only [hd, Complex.ofReal_mul, hm, integral_const_mul] at he
  let F := fun x => f x * Complex.ofReal (lineDeriv ℝ φ (c • x) v)
  let G := fun x => g x * (φ (c • x) : ℂ)
  have he' : (∫ x, F x) = c⁻¹ • -(∫ x, G x) := by
    apply (eq_inv_smul_iff₀ hc.ne').mpr
    rw [Complex.real_smul]
    exact he
  have hF := Measure.integral_comp_inv_smul_of_nonneg volume F hc.le
  have hG := Measure.integral_comp_inv_smul_of_nonneg volume G hc.le
  rw [he', smul_comm, smul_neg, ← hG, smul_neg, ← integral_smul] at hF
  simp only [F,G,smul_inv_smul₀ hc.ne'] at hF
  simp only [smul_mul_assoc]
  exact hF

theorem dilateForm_sobolev (hc : 0 < c) (hu : SobolevFermion u) :
    SobolevFermion (dilateForm c u) := by
  refine ⟨fun s => dilate_mem (hu.1 s) hc, fun s i a =>
    (dilate_mem (hu.2.1 s i a) hc).const_smul (c⁻¹), fun s i a =>
      dilate_weak (hu.2.2.1 s i a) hc, ?_⟩
  intro π s
  exact (Measure.quasiMeasurePreserving_smul (volume : Measure (Configuration N))
    (inv_ne_zero hc.ne')).ae (hu.2.2.2 π s)

theorem dilateForm_supportedInBox (hc : 0 < c) {R : ℝ} (h : SupportedInBox u R) :
    SupportedInBox (dilateForm c u) (c * R) := by
  intro s
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Configuration N))
    (inv_ne_zero hc.ne')).ae (h s)] with x hx
  rintro ⟨i,hi⟩
  refine hx ⟨i,?_⟩
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
  exact (lt_inv_mul_iff₀ hc).mpr hi

theorem dilateForm_exterior (hc : 0 < c) {b : ℝ}
    (h : ∀ s, ∀ᵐ x, (∃ i, ‖x i‖ ≤ b) → u.value s x = 0) :
    ∀ s, ∀ᵐ x, (∃ i, ‖x i‖ ≤ c * b) → (dilateForm c u).value s x = 0 := by
  intro s
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Configuration N))
    (inv_ne_zero hc.ne')).ae (h s)] with x hx
  rintro ⟨i,hi⟩
  refine hx ⟨i,?_⟩
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
  exact (inv_mul_le_iff₀ hc).mpr hi

private lemma dim_conf : Module.finrank ℝ (Configuration N) = 3 * N := by
  simp [Configuration, Space, Module.finrank_pi_fintype, mul_comm]

theorem dilateForm_mass (hc : 0 < c) (u : FormVector N) :
    formMass (dilateForm c u) = c ^ (3*N) * formMass u := by
  rw [formMass, formMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simpa only [smul_eq_mul,dim_conf,dilateForm] using
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖u.value s x‖^2) hc.le

theorem dilateForm_kinetic (hc : 0 < c) (hn : 0 < N) (u : FormVector N) :
    formKinetic (dilateForm c u) = c ^ (3*N-2) * formKinetic u := by
  rw [formKinetic,formKinetic,mul_left_comm]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun a _ => ?_
  have he := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ‖u.gradient s i a x‖^2) hc.le
  simp only [smul_eq_mul,dim_conf] at he
  simp only [dilateForm, norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul,he]
  rw [pow_sub₀ c hc.ne' (by omega),inv_pow]
  ring

private lemma dilate_coulomb (hc : 0 < c) (hn : 0 < N) (f : Configuration N → ℂ)
    (L : Configuration N → Space) (hL : ∀ x, L (c⁻¹ • x) = c⁻¹ • L x) :
    (∫ x, ‖f (c⁻¹ • x)‖^2 / ‖L x‖) = c ^ (3*N-1) * ∫ x, ‖f x‖^2 / ‖L x‖ := by
  have he := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ‖f x‖^2 / ‖L x‖) hc.le
  simp only [smul_eq_mul,dim_conf,hL,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)] at he
  rw [pow_sub₀ c hc.ne' (by omega),pow_one,mul_right_comm,← he]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

theorem dilateForm_nuclear (hc : 0 < c) (hn : 0 < N) (u : FormVector N) :
    formNuclear (dilateForm c u) = c ^ (3*N-1) * formNuclear u := by
  simp only [formNuclear,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
    dilate_coulomb hc hn (u.value s) (fun x => x i) (fun _ => rfl)

theorem dilateForm_repulsion (hc : 0 < c) (hn : 0 < N) (u : FormVector N) :
    formRepulsion (dilateForm c u) = c ^ (3*N-1) * formRepulsion u := by
  simp only [formRepulsion,Finset.mul_sum,mul_ite,mul_zero]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  split
  · exact dilate_coulomb hc hn (u.value s) (fun x => x i - x j)
      (fun x => (smul_sub c⁻¹ (x i) (x j)).symm)
  · rfl

private theorem dilate_limit (hn : 0 < N) (u : FormVector N) (Z : ℝ) :
    Tendsto (fun c => formMass (dilateForm c u)) (𝓝[>] (1:ℝ)) (𝓝 (formMass u)) ∧
    Tendsto (fun c => formEnergy Z (dilateForm c u)) (𝓝[>] (1:ℝ)) (𝓝 (formEnergy Z u)) := by
  have ht : Tendsto (fun c : ℝ => c) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hp (m : ℕ) : Tendsto (fun c : ℝ => c^m) (𝓝[>] 1) (𝓝 1) := by
    simpa using ht.pow m
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] 1, 0 < c :=
    (eventually_mem_nhdsWithin (a := (1:ℝ)) (s := Ioi 1)).mono fun _ h => zero_lt_one.trans h
  constructor
  · have h := (hp (3*N)).mul_const (formMass u)
    rw [one_mul] at h
    exact h.congr' (hpos.mono fun _ hc => (dilateForm_mass hc _).symm)
  · have h := (((hp (3*N-2)).mul_const (formKinetic u)).sub
      (((hp (3*N-1)).mul_const (formNuclear u)).const_mul Z)).add
      ((hp (3*N-1)).mul_const (formRepulsion u))
    simp only [one_mul] at h
    refine h.congr' (hpos.mono fun c hc => ?_)
    dsimp only
    rw [formEnergy_parts, dilateForm_kinetic hc hn, dilateForm_nuclear hc hn,
      dilateForm_repulsion hc hn]

end Dilation

def V_ext (r : ℝ) := -9 / max r innerRadius + screening (max r innerRadius)

private lemma radius_pos : 0 < innerRadius := by norm_num [innerRadius]

theorem V_cont : Continuous V_ext := by
  have hp (r : ℝ) : 0 < max r innerRadius := radius_pos.trans_le (le_max_right _ _)
  unfold V_ext screening
  fun_prop (disch := intro r; have := hp r; positivity)

theorem V_bound (r : ℝ) : |V_ext r| ≤ 65 := by
  let t := max r innerRadius
  have ht : (7:ℝ)/50 ≤ t := le_max_right _ _
  let y := (14/25:ℝ) / (t + 14/25)
  have h0 : 0 ≤ y := div_nonneg (by norm_num) (by linarith)
  have h1 : y ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h2 : 9/t ≤ 65 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h3 : 0 ≤ 9/t := div_nonneg (by norm_num) (by linarith)
  change |-9/t + (5*y - y^2/2)/(14/25)| ≤ 65
  rw [neg_div,abs_le]
  constructor <;> nlinarith [sq_nonneg y, mul_nonneg h0 (sub_nonneg.mpr h1)]

section Radial
variable {ell : ℕ} {τ : ℝ} {p : ℝ → ℂ}

private def ray (p : ℝ → ℂ) (r : ℝ) := r • p r

private theorem ray_smooth (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (ray p) :=
  contDiff_id.smul hp

private def state (a : ℂ →L[ℝ] ℝ) (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (hz : ∀ r, |r| ≤ innerRadius → p r = 0) : RadialState := by
  let f := a ∘ ray p
  have hs : ContDiff ℝ ∞ f := a.contDiff.comp (ray_smooth hp)
  have hk : HasCompactSupport f := by
    refine HasCompactSupport.intro hc.isCompact fun r hr => ?_
    simp [f,ray,image_eq_zero_of_notMem_tsupport hr]
  have hd : deriv f = a ∘ deriv (ray p) := funext fun r =>
    (a.hasFDerivAt.comp_hasDerivAt r
      (((ray_smooth hp).differentiable (by simp) r).hasDerivAt)).deriv
  refine ⟨(f,a ∘ deriv (ray p)),?_,hs.continuous.continuousOn,
    (hs.continuous.memLp_of_hasCompactSupport hk).restrict _, ?_, ?_⟩
  · simp [f,ray,hz _ (abs_of_pos radius_pos).le]
  · change MemLp (a ∘ deriv (ray p)) 2 _
    rw [← hd]
    exact ((hs.continuous_deriv (by simp)).memLp_of_hasCompactSupport hk.deriv).restrict _
  · intro l r _ _
    change (∫ x in l..r, (a ∘ deriv (ray p)) x) = f r - f l
    rw [← hd]
    exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hs.differentiable (by simp) x)
      ((hs.continuous_deriv (by simp)).intervalIntegrable ..)

private theorem ray_split (ell : ℕ) (τ : ℝ) (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (hz : ∀ r, |r| ≤ innerRadius → p r = 0) :
    ordinaryRay V_ext ell τ p =
      radialEnergy ell τ (state Complex.reCLM hp hc hz) +
      radialEnergy ell τ (state Complex.imCLM hp hc hz) := by
  rw [exteriorRay_eq V_cont ell τ hp hc radius_pos.le hz,radialEnergy,radialEnergy,
    ← integral_add (radialDensity_integrable ..) (radialDensity_integrable ..)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change innerRadius < r at hr
  simp only [V_ext,max_eq_left hr.le,SecondPeriod.FluorineExterior.radialDensity,potential,
    state,show ray p = (fun t : ℝ => t • p t) from rfl,Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem radial_zero (ell : ℕ) (τ : ℝ) : radialEnergy ell τ 0 = 0 := by
  simp [radialEnergy,SecondPeriod.FluorineExterior.radialDensity]

theorem radial_nonneg (h : RadialIndexLE ell τ 0) (x : RadialState) :
    0 ≤ radialEnergy ell τ x := by
  by_contra! hn
  have hx : x ≠ 0 := fun he => hn.ne (he ▸ radial_zero ell τ)
  have he (a : ℝ) : radialEnergy ell τ (a • x) = a^2 * radialEnergy ell τ x := by
    rw [radialEnergy, radialEnergy, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [SecondPeriod.FluorineExterior.radialDensity, Submodule.coe_smul_of_tower,
      Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
    ring
  have hd := h (Submodule.span ℝ {x}) (by
    intro y hy
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp y.property
    have h0 : a ≠ 0 := by
      rintro rfl
      exact hy (Subtype.ext (ha.symm.trans (zero_smul ℝ x)))
    rw [← ha,he]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h0) hn)
  rw [finrank_span_singleton hx] at hd
  omega

private theorem high (p : ℝ → ℂ) (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (hz : ∀ r, |r| ≤ innerRadius → p r = 0) :
    0 ≤ ordinaryRay V_ext 2 (-1813/1000) p := by
  have h := radial_nonneg (exterior_index_bounds.higher_floor 2 (by norm_num))
  rw [ray_split _ _ hp hc hz]
  exact add_nonneg (h _) (h _)

end Radial

open MultiLevel (deficit offset)
variable {θ : ℝ} {ell : ℕ} {levels : List ℚ}

private theorem offset_sum (hb : ∀ i, offset θ levels i ≤ 0) (d : ℕ) :
    deficit θ levels ≤ ∑ i : Fin d, offset θ levels i := by
  have he : deficit θ levels = ∑ i ∈ Finset.range levels.length, offset θ levels i := by
    rw [← Fin.sum_univ_eq_sum_range]
    clear hb
    induction levels with
    | nil => simp [deficit]
    | cons a l ih =>
      rw [List.length_cons,Fin.sum_univ_succ]
      have hs (i : Fin l.length) : offset θ (a::l) i.succ.val = offset θ l i.val := by
        simp [offset,i.isLt]
      simp_rw [hs]
      rw [← ih]
      simp [deficit,offset]
  rw [he, Fin.sum_univ_eq_sum_range (offset θ levels)]
  rcases le_total d levels.length with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonpos (Finset.range_mono h)
      (fun i _ _ => hb i)
  refine le_of_eq (Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_)
  simp only [Finset.mem_range] at hi
  simp [offset,hi]

section Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : E →ₗ[ℝ] E} {d : ℕ} {B : OrthonormalBasis (Fin d) ℝ E} {ev : Fin d → ℝ}
  {Q : RadialState → ℝ} {R : E →ₗ[ℝ] RadialState}

private theorem spectral_diagonal (hB : ∀ i, T (B i) = (ev i : ℝ) • B i) (x : E) :
    ⟪x,T x⟫_ℝ = ∑ i, ev i * ‖⟪B i,x⟫_ℝ‖^2 := by
  have he : T x = ∑ i, ⟪B i,x⟫_ℝ • ((ev i : ℝ) • B i) := by
    nth_rw 1 [← B.sum_repr' x]
    simp only [map_sum,map_smul,hB]
  rw [he,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm x (B i),
    Real.norm_eq_abs,sq_abs]
  ring

/-- Finite-dimensional min-max in increasing eigenvalue order. -/
private theorem eigen_bound (hB : ∀ i, T (B i) = (ev i : ℝ) • B i)
    (hm : Monotone ev) (i : Fin d) {w t : ℝ} (hw : 0 < w)
    (hQ : ∀ V : Submodule ℝ RadialState, (∀ x : V, x ≠ 0 → Q x.val < 0) →
      Module.finrank ℝ V ≤ i.val)
    (hR : ∀ x, w * Q (R x) = ⟪x,T x⟫_ℝ - t*‖x‖^2) :
    t ≤ ev i := by
  classical
  by_contra! hlt
  let j : Fin (i.val+1) → Fin d := Fin.castLE i.isLt
  have hj : Function.Injective j := Fin.castLE_injective _
  let P : (Fin (i.val+1) → ℝ) →ₗ[ℝ] E :=
    { toFun := fun x => ∑ k, x k • B (j k)
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  have hP : Function.Injective P := by
    intro x y h
    funext k
    have he (z) : ⟪B (j k),P z⟫_ℝ = z k :=
      (B.orthonormal.comp j hj).inner_right_sum z (Finset.mem_univ k)
    rw [← he x,h,he y]
  have hneg (x) (hx : x ≠ 0) : Q (R (P x)) < 0 := by
    apply neg_of_mul_neg_right _ hw.le
    rw [hR,sub_neg,spectral_diagonal hB]
    refine lt_of_le_of_lt (b := ev i * ‖P x‖^2) ?_
      (mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (norm_pos_iff.mpr
        (fun h => hx (hP (h.trans (map_zero P).symm))))))
    rw [← B.sum_sq_norm_inner_right (P x),Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases le_or_gt k i with hki | hki
    · exact mul_le_mul_of_nonneg_right (hm hki) (sq_nonneg _)
    have hz : ⟪B k,P x⟫_ℝ = 0 := by
      have hne (l) : k ≠ j l := (lt_of_le_of_lt
        (show j l ≤ i from Nat.le_of_lt_succ l.isLt) hki).ne'
      change ⟪B k,∑ l, x l • B (j l)⟫_ℝ = 0
      simp only [inner_sum,inner_smul_right,B.orthonormal.inner_eq_zero (hne _),
        mul_zero,Finset.sum_const_zero]
    simp [hz]
  have hz := hR 0
  simp only [map_zero,inner_zero_left,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left hw.ne'
  let A := R.comp P
  have ha : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    exact (hneg x hn).ne ((congrArg Q hx).trans h0)
  have hn : ∀ x : LinearMap.range A, x ≠ 0 → Q x.val < 0 := by
    rintro ⟨_,x,rfl⟩ hx
    apply hneg
    rintro rfl
    exact hx (Subtype.ext (map_zero A))
  have he := hQ (LinearMap.range A) hn
  rw [LinearMap.finrank_range_of_inj ha,Module.finrank_pi,Fintype.card_fin] at he
  exact Nat.not_succ_le_self i.val he

private theorem finite_occupation [FiniteDimensional ℝ E] (hT : T.IsSymmetric)
    {μ w : ℝ} (hμ : 0 ≤ μ) (hw : 0 < w)
    (hb : ∀ i, offset θ levels i ≤ 0)
    (hQ : ∀ i, RadialIndexLE ell (θ + offset θ levels i) i)
    (hR : ∀ t x, w * radialEnergy ell t (R x) = ⟪x,T x⟫_ℝ - t*‖x‖^2)
    {ι : Type} (s : Finset ι) (f : ι → E)
    (hp : ∀ e : E, ‖e‖ = 1 → ∑ m ∈ s, ‖⟪e,f m⟫_ℝ‖^2 ≤ μ) :
    deficit θ levels * μ ≤ ∑ m ∈ s, (⟪f m,T (f m)⟫_ℝ - θ*‖f m‖^2) := by
  classical
  generalize hd : Module.finrank ℝ E = d
  let b := (hT.eigenvectorBasis hd).reindex Fin.revPerm.symm
  let l := fun i => hT.eigenvalues hd (Fin.revPerm i)
  have he (i) : T (b i) = (l i : ℝ) • b i := by
    simp only [b,l,OrthonormalBasis.reindex_apply, Equiv.symm_symm,hT.apply_eigenvectorBasis]
    rfl
  have hmono : Monotone l :=
    fun _ _ hij => hT.eigenvalues_antitone hd (Fin.rev_le_rev.mpr hij)
  have hl (i : Fin d) : θ + offset θ levels i.val ≤ l i :=
    eigen_bound he hmono i hw (Q := radialEnergy ell _) (hQ i.val) (hR _)
  have hx (x : E) : (∑ i, offset θ levels i.val * ‖⟪b i,x⟫_ℝ‖^2) ≤
      ⟪x,T x⟫_ℝ - θ*‖x‖^2 := by
    rw [spectral_diagonal he,← b.sum_sq_norm_inner_right x,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hl i]) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right (offset_sum hb d) hμ)
    (le_trans ?_ (Finset.sum_le_sum fun m _ => hx (f m)))
  rw [Finset.sum_mul,Finset.sum_comm (s := s)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonpos_left (hp (b i) (b.orthonormal.norm_eq_one _)) (hb _)

end Spectral

section Bilinear

private def mixed (ell : ℕ) (x y : RadialState) (r : ℝ) :=
  x.val.2 r * y.val.2 r / 2 + potential ell r * x.val.1 r * y.val.1 r

private lemma mixed_int (ell : ℕ) (x y : RadialState) :
    IntegrableOn (mixed ell x y) (Ioi innerRadius) := by
  have h := (((radialDensity_integrable ell 0 (x+y)).sub
    (radialDensity_integrable ell 0 x)).sub (radialDensity_integrable ell 0 y)).const_mul (1/2 : ℝ)
  exact h.congr (Eventually.of_forall fun r => by
    simp only [Pi.sub_apply,SecondPeriod.FluorineExterior.radialDensity,mixed,
      Submodule.coe_add,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring)

private def pairing (ell : ℕ) (w : ℝ) (x y : RadialState) :=
  w * ∫ r in Ioi innerRadius, mixed ell x y r

private lemma pairing_symm (ell : ℕ) (w : ℝ) (x y : RadialState) :
    pairing ell w x y = pairing ell w y x := by
  unfold pairing
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  unfold mixed
  ring

private lemma pairing_add (ell : ℕ) (w : ℝ) (x y z : RadialState) :
    pairing ell w x (y + z) = pairing ell w x y + pairing ell w x z := by
  unfold pairing
  rw [← mul_add,← integral_add (mixed_int ..) (mixed_int ..)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [mixed,Submodule.coe_add,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  ring

private lemma pairing_smul (ell : ℕ) (w : ℝ) (x y : RadialState) (a : ℝ) :
    pairing ell w x (a • y) = a * pairing ell w x y := by
  unfold pairing
  rw [mul_left_comm a,← integral_const_mul a]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [mixed,Submodule.coe_smul_of_tower,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem radial_operator (ell : ℕ) (w : ℝ) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (j : W →ₗ[ℝ] RadialState) [FiniteDimensional ℝ W] :
    ∃ T : W →ₗ[ℝ] W, T.IsSymmetric ∧ ∀ p : W, ⟪p,T p⟫_ℝ = w * radialEnergy ell 0 (j p) := by
  classical
  let B (p : W) : W →ₗ[ℝ] ℝ :=
    { toFun := fun q => pairing ell w (j p) (j q)
      map_add' := fun q u => by simp only [map_add,pairing_add]
      map_smul' := fun a q => by simp only [map_smul, RingHom.id_apply,pairing_smul,smul_eq_mul] }
  let functional (p : W) : StrongDual ℝ W := (B p).toContinuousLinearMap
  let A (p : W) := (InnerProductSpace.toDual ℝ W).symm (functional p)
  have hA (p q : W) : ⟪A p,q⟫_ℝ = pairing ell w (j p) (j q) :=
    by unfold A; rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hB (p q : W) : ⟪p,A q⟫_ℝ = pairing ell w (j p) (j q) := by
    rw [real_inner_comm, hA, pairing_symm]
  let T : W →ₗ[ℝ] W :=
    { toFun := A
      map_add' := fun q u => ext_inner_left ℝ fun p => by
        simp only [inner_add_right,hB,map_add,pairing_add]
      map_smul' := fun a q => ext_inner_left ℝ fun p => by
        simp only [RingHom.id_apply,real_inner_smul_right,hB,map_smul,pairing_smul] }
  refine ⟨T,fun p q => (hA p q).trans (hB p q).symm,fun p => (hB p p).trans ?_⟩
  unfold pairing radialEnergy
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  unfold mixed SecondPeriod.FluorineExterior.radialDensity
  ring

end Bilinear

open Occupation MultiLevel
open OAI.Coulomb (inner_toLp_complex integrable_star_mul)

section Profiles

private def part (a : ℂ →L[ℝ] ℝ) (p : Profile) : Profile :=
  ⟨fun r => (a (p.val r) : ℂ), Complex.ofRealCLM.contDiff.comp (a.contDiff.comp p.property.1),
    p.property.2.1.comp_left (g := fun z => (a z : ℂ)) (by simp),
    fun r => by simp [p.property.2.2 r]⟩

private def realProfile (p : Profile) : Prop := ∀ r, (p.val r).im = 0

private lemma part_real (a : ℂ →L[ℝ] ℝ) (p : Profile) : realProfile (part a p) :=
  fun _ => Complex.ofReal_im _

private lemma re_im (p : Profile) :
    p = part Complex.reCLM p + Complex.I • part Complex.imCLM p := by
  apply Subtype.ext
  funext r
  change p.val r = ((p.val r).re : ℂ) + Complex.I * ((p.val r).im : ℂ)
  rw [mul_comm,Complex.re_add_im]

private lemma pair_real {f g : Space → ℂ} (hf : MemLp f 2) (hg : MemLp g 2)
    (h : ∀ x, (f x).im = 0) (h' : ∀ x, (g x).im = 0) :
    (⟪hf.toLp f,hg.toLp g⟫_ℂ).im = 0 := by
  rw [inner_toLp_complex hf hg,← RCLike.im_eq_complex_im,← integral_im (integrable_star_mul hf hg)]
  simp [h,h']

private lemma real_pauli (A : Profile →ₗ[ℂ] OneL2)
    (h : ∀ p q, realProfile p → realProfile q → (⟪A p,A q⟫_ℂ).im = 0)
    (p q : Profile) (hp : realProfile p) :
    ‖⟪A p,A (part Complex.reCLM q)⟫_ℝ‖^2 + ‖⟪A p,A (part Complex.imCLM q)⟫_ℝ‖^2 =
      ‖⟪A p,A q⟫_ℂ‖^2 := by
  conv_rhs => rw [re_im q,map_add,map_smul,inner_add_right,inner_smul_right]
  have he (u v : OneL2) : ⟪u,v⟫_ℝ = (⟪u,v⟫_ℂ).re := by
    have hc := norm_add_sq (𝕜 := ℂ) u v
    rw [RCLike.re_eq_complex_re] at hc
    linarith only [hc,norm_add_sq_real u v]
  simp only [he,Real.norm_eq_abs,sq_abs,
    Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im,h _ _ hp (part_real _ _)]
  ring

private def valid (p : Ray) : Prop := ∀ r, |r| ≤ innerRadius → p.val r = 0

private def radial (a : ℂ →L[ℝ] ℝ) (p : Ray) (h : valid p) :=
  state a p.property.1 p.property.2 h

private lemma radial_eq (a b : ℂ →L[ℝ] ℝ) (p q : Ray) (hp : valid p) (hq : valid q)
    (he : ∀ r, a (p.val r) = b (q.val r)) : radial a p hp = radial b q hq := by
  have h : a ∘ ray p.val = b ∘ ray q.val := by
    funext r
    simp only [Function.comp_apply,ray,map_smul,he]
  have hd (x : Ray) (L : ℂ →L[ℝ] ℝ) :
      L ∘ deriv (ray x.val) = deriv (L ∘ ray x.val) := funext fun r =>
    (L.hasFDerivAt.comp_hasDerivAt r
      (((ray_smooth x.property.1).differentiable (by simp) r).hasDerivAt)).deriv.symm
  exact Subtype.ext (Prod.ext h (by
    change a ∘ deriv (ray p.val) = b ∘ deriv (ray q.val)
    rw [hd p a,hd q b,h]))

private lemma radial_im_zero (p : Ray) (hp : valid p) (hi : ∀ r, (p.val r).im = 0) :
    radial Complex.imCLM p hp = 0 := by
  rw [radial_eq Complex.imCLM 0 p p hp hp (fun r => hi r)]
  exact Subtype.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

private def radialMap {W : Type} [AddCommGroup W] [Module ℝ W]
    (j : W →ₗ[ℝ] Ray) (h : ∀ x, valid (j x)) : W →ₗ[ℝ] RadialState where
  toFun x := radial Complex.reCLM (j x) (h x)
  map_add' x y := by
    have he : ray (j (x+y)).val = ray (j x).val + ray (j y).val := by
      funext r
      simp [ray,smul_add]
    have hd (z : W) := (ray_smooth (j z).property.1).differentiable (by simp)
    apply Subtype.ext
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · change Complex.reCLM (ray (j (x+y)).val r) = _ + _
      rw [he,Pi.add_apply,map_add]
      rfl
    · change Complex.reCLM (deriv (ray (j (x+y)).val) r) = _ + _
      rw [he,deriv_add (hd x r) (hd y r),map_add]
      rfl
  map_smul' a x := by
    have he : ray (j (a • x)).val = a • ray (j x).val := by
      funext r
      rw [map_smul]
      exact smul_comm r a ((j x).val r)
    have hd := (ray_smooth (j x).property.1).differentiable (by simp)
    apply Subtype.ext
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · change Complex.reCLM (ray (j (a • x)).val r) = a • _
      rw [he, Pi.smul_apply,map_smul]
      rfl
    · change Complex.reCLM (deriv (ray (j (a • x)).val) r) = a • _
      rw [he,deriv_const_smul a (hd r),map_smul]
      rfl

/-- Each real orbital is represented in spatial L², including its angular
normalization. The radial map on this span therefore has mass factor w. -/
private theorem projected {μ w : ℝ} (hμ : 0 ≤ μ) (hw : 0 < w)
    (hb : ∀ i, offset θ levels i ≤ 0)
    (hQ : ∀ i, RadialIndexLE ell (θ + offset θ levels i) i)
    (A : Profile →ₗ[ℂ] OneL2) (ha : Function.Injective A)
    (hr : ∀ p q, realProfile p → realProfile q → (⟪A p,A q⟫_ℂ).im = 0)
    (J : Profile →ₗ[ℂ] Ray) (ρ : ℝ → ℝ) (hj : ∀ p r, (J p).val r = ρ r • p.val r)
    (hm : ∀ t p, w * ordinaryRay V_ext ell t (J p).val =
      w * ordinaryRay V_ext ell 0 (J p).val - t * ‖A p‖^2)
    {ι : Type} (s : Finset ι) (v : ι → Profile) (hv : ∀ m, valid (J (v m)))
    (hp : ∀ p, ‖A p‖ = 1 → ∑ m ∈ s, ‖⟪A p,A (v m)⟫_ℂ‖^2 ≤ μ) :
    deficit θ levels * μ ≤ ∑ m ∈ s, w * ordinaryRay V_ext ell θ (J (v m)).val := by
  classical
  let proj (b : Bool) := if b then Complex.imCLM else Complex.reCLM
  let t := s ×ˢ (Finset.univ : Finset Bool)
  let f (z : ι × Bool) := part (proj z.2) (v z.1)
  have hpart (a : ℂ →L[ℝ] ℝ) (q : Profile) (r : ℝ) :
      (J (part a q)).val r = (a ((J q).val r) : ℂ) := by
    rw [hj,hj,map_smul]
    simp [part,Complex.real_smul]
  have hf (z) : valid (J (f z)) := by
    intro r hr
    unfold f
    rw [hpart,hv _ r hr,map_zero,Complex.ofReal_zero]
  obtain ⟨Y,hY⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  have hy (p) : Y (A p) = p := DFunLike.congr_fun hY p
  -- The real and imaginary components share the same eigenbasis.
  -- Their squared coefficients add to one complex Pauli contraction.
  let W := Submodule.span ℝ (Set.range fun z : t => A (f z.val))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hg' (x : OneL2) (hx : x ∈ W) : A (Y x) = x ∧ realProfile (Y x) ∧ valid (J (Y x)) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,rfl⟩ := hx
      rw [hy]
      exact ⟨rfl,part_real _ _,hf _⟩
    | zero => simp [realProfile,valid]
    | add x y _ _ hx hy =>
      rw [map_add,map_add,hx.1,hy.1,map_add]
      refine ⟨rfl,fun r => ?_, fun r h => ?_⟩
      · simp [hx.2.1 r,hy.2.1 r]
      · simp [hx.2.2 r h,hy.2.2 r h]
    | smul a x _ hx =>
      rw [LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower,hx.1,LinearMap.map_smul_of_tower]
      refine ⟨rfl,fun r => ?_,fun r h => ?_⟩
      · simp [Complex.real_smul,hx.2.1 r]
      · simp [hx.2.2 r h]
  have hg (x : W) := hg' x.val x.property
  let j := ((J.comp Y).restrictScalars ℝ).comp W.subtype
  let R := radialMap j (fun x => (hg x).2.2)
  obtain ⟨T,hT,hB⟩ := radial_operator ell w R
  have he (τ : ℝ) (x : W) : radialEnergy ell τ (R x) =
      ordinaryRay V_ext ell τ (J (Y x.val)).val := by
    have hi (r : ℝ) : ((J (Y x.val)).val r).im = 0 := by
      rw [hj]
      simp [Complex.real_smul,(hg x).2.1 r]
    let q := J (Y x.val)
    have hz : valid q := (hg x).2.2
    rw [ray_split ell τ q.property.1 q.property.2 hz,
      show state Complex.imCLM q.property.1 q.property.2 hz = 0 from radial_im_zero q hz hi,
      radial_zero,add_zero]
    rfl
  have hR (τ : ℝ) (x : W) :
      w * radialEnergy ell τ (R x) = ⟪x,T x⟫_ℝ - τ * ‖x‖^2 := by
    rw [hB,he,he,hm τ,(hg x).1]
    rfl
  let g (z : ι × Bool) : W := if h : z ∈ t then
    ⟨A (f z), Submodule.subset_span ⟨⟨z,h⟩,rfl⟩⟩ else 0
  have hval (m) (h : m ∈ s) (b) : (g (m,b)).val = A (part (proj b) (v m)) := by
    simp [g,t,h,f]
  have hpauli (x : W) (hx : ‖x‖ = 1) : ∑ z ∈ t, ‖⟪x,g z⟫_ℝ‖^2 ≤ μ := by
    refine le_trans (le_of_eq ?_) (hp (Y x.val) (by rw [(hg x).1]; exact hx))
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m h => ?_
    rw [Fintype.sum_bool,add_comm,← real_pauli A hr _ _ (hg x).2.1,(hg x).1]
    change ‖⟪x.val,(g (m,false)).val⟫_ℝ‖^2 + ‖⟪x.val,(g (m,true)).val⟫_ℝ‖^2 = _
    rw [hval m h,hval m h]
    rfl
  refine (finite_occupation hT hμ hw hb hQ hR t g hpauli).trans_eq ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun m h => ?_
  have hv' (b : Bool) : R (g (m,b)) = radial (proj b) (J (v m)) (hv m) := by
    refine radial_eq Complex.reCLM (proj b) (j (g (m,b))) (J (v m))
      (hg (g (m,b))).2.2 (hv m) fun r => ?_
    change Complex.reCLM ((J (Y (g (m,b)).val)).val r) = _
    rw [hval m h,hy,hpart,Complex.reCLM_apply,Complex.ofReal_re]
  rw [Fintype.sum_bool,add_comm,← hR,← hR,hv',hv',← mul_add,
    ray_split ell θ (J (v m)).property.1 (J (v m)).property.2 (hv m)]
  rfl

end Profiles

private def floorE : ℝ := -1813/1000
private def sLevels : List ℚ := [-8683/1000,-2594/1000]
private def pLevels : List ℚ := [-4857/1000]

private lemma s_offset (i : ℕ) : offset floorE sLevels i ≤ 0 ∧
    RadialIndexLE 0 (floorE + offset floorE sLevels i) i := by
  rcases i with _|(_|i)
  · norm_num [offset,floorE,sLevels]
    convert exterior_index_bounds.s_ground using 1
    norm_num
  · norm_num [offset,floorE,sLevels]
    convert exterior_index_bounds.s_second using 1
    norm_num
  · have h : offset floorE sLevels (i+2) = 0 := by simp [offset,sLevels]
    rw [h,add_zero]
    exact ⟨le_rfl,fun V hV => (exterior_index_bounds.s_floor V hV).trans (by omega)⟩

private lemma p_offset (i : ℕ) : offset floorE pLevels i ≤ 0 ∧
    RadialIndexLE 1 (floorE + offset floorE pLevels i) i := by
  cases i with
  | zero =>
    norm_num [offset,floorE,pLevels]
    convert exterior_index_bounds.p_ground using 1
    norm_num
  | succ i =>
    have h : offset floorE pLevels (i+1) = 0 := by simp [offset,pLevels]
    rw [h,add_zero]
    exact ⟨le_rfl,fun V hV => (exterior_index_bounds.p_floor V hV).trans (by omega)⟩

private lemma ordinary_shift (f : Space → ℂ) (τ : ℝ) :
    ordinary V_ext τ f = ordinary V_ext 0 f - τ * (∫ x, ‖f x‖^2) := by
  unfold ordinary Angular.shifted
  ring

variable {ι : Type} {n N : ℕ} {u : FormVector (n+1)}

private lemma slice_zero (hz : ∀ s x, (∃ i, ‖x i‖ ≤ innerRadius) → u.value s x = 0)
    (i : Fin (n+1)) (e : TailL2 n) (σ : Fin 2) (x : Space) (hx : ‖x‖ ≤ innerRadius) :
    sliceFn i u.value e σ x = 0 := by
  unfold sliceFn
  apply integral_eq_zero_of_ae
  filter_upwards with y
  have he : (splitParticle i).symm ((σ,x),y) i = (σ,x) := by
    simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
  rw [joint,hz _ _ ⟨i,by rw [he]; exact hx⟩,mul_zero,Pi.zero_apply]

private def loss := deficit floorE sLevels + 3 * deficit floorE pLevels

private theorem spin_estimate (h : SmoothState u)
    (hz : ∀ s x, (∃ i, ‖x i‖ ≤ innerRadius) → u.value s x = 0)
    (i : Fin (n+1)) (σ : Fin 2) {e : ι → TailL2 n} (he : Orthonormal ℂ e) (t : Finset ι) :
    floorE * (∑ m ∈ t, ∫ x, ‖sliceFn i u.value (e m) σ x‖^2) +
      loss * (formMass u / ((n+1 : ℕ) : ℝ)) ≤
      ∑ m ∈ t, ordinary V_ext 0 (sliceFn i u.value (e m) σ) := by
  let f := fun m => sliceFn i u.value (e m) σ
  have H (m) := h.slice_regular i (e m) σ
  have hz' (m) := sp_zero_ball (H m).1 (H m).2.1 (slice_zero hz i (e m) σ)
  let μ := formMass u / ((n+1 : ℕ) : ℝ)
  have hμ : 0 ≤ μ := div_nonneg (formMass_nonneg u) (by positivity)
  have h0 : deficit floorE sLevels * μ ≤
      ∑ m ∈ t, 4 * Real.pi * ordinaryRay V_ext 0 floorE (Angular.sphereAvg (f m)) := by
    refine projected hμ (show 0 < 4*Real.pi by positivity)
      (fun j => (s_offset j).1) (fun j => (s_offset j).2) embed embed_injective
      (fun p q hp hq => pair_real (spatial_mem p) (spatial_mem q) (fun _ => hp _) (fun _ => hq _))
      sRay (fun _ => 1) (fun p r => (one_smul ℝ (p.val r)).symm) ?_
      t (fun m => project (H m).1 (H m).2.1) (fun m => (hz' m).1) ?_
    · intro τ p
      change 4 * Real.pi * ordinaryRay V_ext 0 τ p.val =
        4 * Real.pi * ordinaryRay V_ext 0 0 p.val - τ * ‖p‖^2
      rw [← Angular.ordinary_s V_cont,← Angular.ordinary_s V_cont,profile_mass,ordinary_shift _ τ]
    intro q hq
    refine le_trans (le_of_eq ?_) (spin_bound h.sobolev (fun s => (h.smooth s).continuous)
      i he t σ q hq)
    exact Finset.sum_congr rfl fun m _ => congrArg (fun z : ℂ => ‖z‖^2)
      (project_pair q (H m).1 (H m).2.1)
  have h1 (j : Fin 3) : deficit floorE pLevels * μ ≤
      ∑ m ∈ t, Angular.pWeight * ordinaryRay V_ext 1 floorE (Angular.pAvg j (f m)) := by
    let v := fun m => Angular.pProject j (H m).1 (H m).2.1
    have hreal (p : Profile) (hp : realProfile p) (x : Space) :
        (Angular.pSpatial j p x).im = 0 := by simp [Angular.pSpatial,Complex.real_smul,hp _]
    have hp := projected hμ Angular.pWeight_pos
      (fun k => (p_offset k).1) (fun k => (p_offset k).2) (pEmbed j) (p_injective j)
      (fun p q hp hq => pair_real (p_mem j p) (p_mem j q) (hreal p hp) (hreal q hq))
      cartesianRay id (fun _ _ => rfl) (by
        intro τ p
        change Angular.pWeight * ordinaryRay V_ext 1 τ (Angular.pRay p) =
          Angular.pWeight * ordinaryRay V_ext 1 0 (Angular.pRay p) - τ * ‖pEmbed j p‖^2
        rw [← Angular.ordinary_p V_cont τ j,← Angular.ordinary_p V_cont 0 j,
          p_mass,ordinary_shift _ τ]) t v (fun m => (hz' m).2.1 j) (by
        intro q hq
        refine le_trans (le_of_eq ?_) (p_spin_bound j h.sobolev (fun s => (h.smooth s).continuous)
          i he t σ q hq)
        exact Finset.sum_congr rfl fun m _ => congrArg (fun z : ℂ => ‖z‖^2)
          (p_project_pair j q (H m).1 (H m).2.1))
    refine hp.trans_eq (Finset.sum_congr rfl fun m _ => ?_)
    change Angular.pWeight * ordinaryRay V_ext 1 floorE (Angular.pRay (v m)) = _
    unfold v
    rw [Angular.pProject_ray]
  have h3 := Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 j
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at h3
  have ha := add_le_add h0 h3
  rw [← Finset.sum_add_distrib] at ha
  have H' := ha.trans (Finset.sum_le_sum (s := t) fun m _ =>
    exterior_sp_lower V_cont high (H m).1 (H m).2.1 (slice_zero hz i (e m) σ))
  simp only [fun f => ordinary_shift f floorE,
    Finset.sum_sub_distrib,← Finset.mul_sum] at H'
  unfold μ at H'
  unfold loss
  linarith only [H']

/-- Ordinary one-body form, separated by electron for the Parseval limit. -/
def ordinaryAt (V : ℝ → ℝ) (τ : ℝ) (u : FormVector N) (i : Fin N) :=
  1/2 * (∑ s, ∑ a, ∫ x, ‖u.gradient s i a x‖^2) +
    (∑ s, ∫ x, V ‖x i‖ * ‖u.value s x‖^2) - τ * formMass u

section Series

/- The scalar Parseval lemmas in RealAngularP1 are private. Here we use
the same nonnegative series for the three unweighted partial derivatives. -/
private lemma joint_mem {f : Spins N → Configuration N → ℂ} (h : ∀ s, MemLp (f s) 2)
    (hc : ∀ s, Continuous (f s)) : MemLp (joint f) 2 (sitesMeasure N) := by
  have hm : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_right fun s => (hc s).measurable
  have hL : MemLp (Function.uncurry f) 2 (Measure.count.prod volume) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    apply (integrable_prod_iff (hm.aestronglyMeasurable.norm.pow 2)).mpr
    exact ⟨Measure.ae_count_iff.mpr fun s => (h s).norm.integrable_sq,
      integrable_count_iff.mpr Summable.of_finite⟩
  exact hL.comp_measurePreserving (splitSite_mp N)

variable [Countable ι]

/-- Integrate one nonnegative Parseval identity at a time. -/
private theorem weighted_parseval
    (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n))
    {g : Spins (n+1) → Configuration (n+1) → ℂ}
    (hg : ∀ s, Continuous (g s)) (hc : ∀ s, HasCompactSupport (g s))
    {w : Space → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hi : ∀ s, Integrable fun x => w (x i) * ‖g s x‖^2) :
    (∀ m σ, Integrable (fun x => w x * ‖sliceFn i g (B m) σ x‖^2)) ∧
      HasSum (fun m => ∑ σ, ∫ x, w x * ‖sliceFn i g (B m) σ x‖^2)
        (∑ s, ∫ x, w (x i) * ‖g s x‖^2) := by
  let F := fun p : Site × Sites n => joint g ((splitParticle i).symm p)
  let U := fun z : Sites (n+1) => w (z i).2 * ‖joint g z‖^2
  let V := fun p : Site × Sites n => w p.1.2 * ‖F p‖^2
  have hL : MemLp F 2 (siteMeasure.prod (sitesMeasure n)) :=
    (joint_mem (fun s => (hg s).memLp_of_hasCompactSupport (hc s)) hg).comp_measurePreserving
      (splitParticle_mp i).symm
  have hU : Integrable U (sitesMeasure (n+1)) := by
    let G := fun p : Spins (n+1) × Configuration (n+1) => w (p.2 i) * ‖g p.1 p.2‖^2
    have hG : Measurable G := measurable_from_prod_countable_right
      (fun s => (hw.comp (measurable_pi_apply i)).mul ((hg s).measurable.norm.pow_const 2))
    have ht : Integrable G (Measure.count.prod volume) :=
      (integrable_prod_iff hG.aestronglyMeasurable).mpr
        ⟨Measure.ae_count_iff.mpr hi,integrable_count_iff.mpr Summable.of_finite⟩
    exact (splitSite_mp _).integrable_comp_of_integrable ht
  have he : V = U ∘ (splitParticle i).symm := by
    funext p
    have he : (splitParticle i).symm p i = p.1 := by
      simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
    simp only [Function.comp_apply,V,U,F,he]
  have hV : Integrable V (siteMeasure.prod (sitesMeasure n)) :=
    he.symm ▸ (splitParticle_mp i).symm.integrable_comp_of_integrable hU
  let b := fun (m : ι) (z : Site) => w z.2 * ‖sliceFn i g (B m) z.1 z.2‖^2
  let v := fun z : Site => ∫ y, V (z,y) ∂sitesMeasure n
  have hm (m) : AEStronglyMeasurable (b m) siteMeasure :=
    (hw.comp measurable_snd).aestronglyMeasurable.mul
      ((OAI.Coulomb.fiberContract_memLp (Lp.memLp (B m)) hL).aestronglyMeasurable.norm.pow 2)
  have hb (m) (z) : 0 ≤ b m z := mul_nonneg (hn _) (sq_nonneg _)
  have hs : ∀ᵐ z ∂siteMeasure, HasSum (fun m => b m z) (v z) := by
    filter_upwards [OAI.Coulomb.memLp_fiber_ae hL] with z hz
    unfold v V
    dsimp only
    rw [integral_const_mul]
    exact (parseval B hz).mul_left _
  have hi' (m) : Integrable (b m) siteMeasure :=
    hV.integral_prod_left.mono_nonneg (hm m) (Eventually.of_forall (hb m))
      (hs.mono fun z h => le_hasSum h m (fun j _ => hb j z))
  refine ⟨fun m σ => Measure.ae_count_iff.mp (hi' m).prod_right_ae σ,?_⟩
  have ht := Angular.integral_nonneg_series hm
    (fun m => Eventually.of_forall (hb m)) hV.integral_prod_left hs
  rw [← integral_prod _ hV,he] at ht
  have hv : (∫ z, (U ∘ (splitParticle i).symm) z ∂siteMeasure.prod (sitesMeasure n)) =
      ∑ s, ∫ x, w (x i) * ‖g s x‖^2 :=
    ((splitParticle_mp i).symm.integral_comp' U).trans (site_integral hU)
  rw [hv] at ht
  exact ht.congr_fun fun m => by
    rw [integral_prod _ (hi' m),integral_count]

private lemma weighted_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    {f : E → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    {w : E → ℝ} (hw : Continuous w) :
    Integrable (fun x => w x * ‖f x‖^2) := by
  refine (hw.mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hc.isCompact ?_)
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

private theorem value_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n))
    {w : Space → ℝ} (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) :
    (∀ m σ, Integrable (fun x => w x * ‖sliceFn i u.value (B m) σ x‖^2)) ∧
      HasSum (fun m => ∑ σ, ∫ x, w x * ‖sliceFn i u.value (B m) σ x‖^2)
        (∑ s, ∫ x, w (x i) * ‖u.value s x‖^2) :=
  weighted_parseval i B (fun s => (h.smooth s).continuous) h.compact hw.measurable hn
    (fun s => weighted_integrable (h.smooth s).continuous (h.compact s)
      (hw.comp (continuous_apply i)))

private theorem mass_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2) (formMass u) := by
  simpa only [one_mul,formMass] using (value_series h i B (w := fun _ => 1)
    continuous_const (fun _ => zero_le_one)).2

private theorem gradient_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) (a : Fin 3) :
    HasSum (fun m => ∑ σ, ∫ x, ‖sliceFn i (fun s => u.gradient s i a) (B m) σ x‖^2)
      (∑ s, ∫ x, ‖u.gradient s i a x‖^2) := by
  simpa only [one_mul] using (weighted_parseval i B
    (fun s => (h.grad_smooth i a s).continuous) (h.grad_compact i a) (w := fun _ => 1)
    measurable_const (fun _ => zero_le_one)
    (fun s => by simp only [one_mul]; exact (h.sobolev.2.1 s i a).norm.integrable_sq)).2

private theorem potential_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, ∫ x, V_ext ‖x‖ * ‖sliceFn i u.value (B m) σ x‖^2)
      (∑ s, ∫ x, V_ext ‖x i‖ * ‖u.value s x‖^2) := by
  let w := fun x : Space => V_ext ‖x‖ + 65
  have hw : Continuous w := (V_cont.comp continuous_norm).add continuous_const
  have hn (x) : 0 ≤ w x := by
    unfold w
    linarith [(abs_le.mp (V_bound ‖x‖)).1]
  have H := (value_series h i B hw hn).2.sub ((mass_series h i B).mul_left 65)
  have he {X : Type} [MeasureSpace X] (f : X → ℂ) (g : X → Space)
      (hi : Integrable (fun x => w (g x) * ‖f x‖^2)) (hm : Integrable (fun x => ‖f x‖^2)) :
      (∫ x, w (g x) * ‖f x‖^2) - 65 * (∫ x, ‖f x‖^2) =
      ∫ x, V_ext ‖g x‖ * ‖f x‖^2 := by
    rw [← integral_const_mul,← integral_sub hi (hm.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold w
    ring
  have ht : (∑ s, ∫ x, w (x i) * ‖u.value s x‖^2) - 65 * formMass u =
      ∑ s, ∫ x, V_ext ‖x i‖ * ‖u.value s x‖^2 := by
    rw [formMass,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => he (u.value s) (fun x => x i)
      (weighted_integrable (h.smooth s).continuous (h.compact s) (hw.comp (continuous_apply i)))
      (h.sobolev.1 s).norm.integrable_sq
  rw [← ht]
  refine H.congr_fun fun m => ?_
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hf := h.slice_regular i (B m) σ
  symm
  exact he _ id (value_series h i B hw hn |>.1 m σ)
    ((hf.1.continuous.memLp_of_hasCompactSupport (p := 2) hf.2.1).norm.integrable_sq)

private theorem slice_energy (h : SmoothState u) (i : Fin (n+1)) (e : TailL2 n) (σ : Fin 2) :
    ordinary V_ext 0 (sliceFn i u.value e σ) =
      1/2 * (∑ a, ∫ x, ‖sliceFn i (fun s => u.gradient s i a) e σ x‖^2) +
        ∫ x, V_ext ‖x‖ * ‖sliceFn i u.value e σ x‖^2 := by
  obtain ⟨hs,hc,hd⟩ := h.slice_regular i e σ
  have hg (a : Fin 3) : Integrable
      (fun x => ‖sliceFn i (fun s => u.gradient s i a) e σ x‖^2) := by
    let v := spaceDirections a
    have he : sliceFn i (fun s => u.gradient s i a) e σ =
        fun x => fderiv ℝ (sliceFn i u.value e σ) x v := funext fun x =>
      (hd x a).symm.trans ((hs.differentiable (by simp) x).lineDeriv_eq_fderiv)
    rw [he]
    exact ((smooth_derivative_continuous hs v).norm.pow 2).integrable_of_hasCompactSupport
      (compact_norm_sq (compact_derivative hc v))
  rw [ordinary_eq V_cont _ (Angular.smooth_regular hs hc)]
  simp_rw [hd,sub_zero]
  have hv : Integrable (fun x => V_ext ‖x‖ * ‖sliceFn i u.value e σ x‖^2) :=
    weighted_integrable hs.continuous hc (V_cont.comp continuous_norm)
  rw [integral_add ((integrable_finsetSum Finset.univ (fun a _ => hg a)).div_const 2)
    hv,integral_div,
    integral_finsetSum _ (fun a _ => hg a),one_div,inv_mul_eq_div]

private theorem energy_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, ordinary V_ext 0 (sliceFn i u.value (B m) σ))
      (ordinaryAt V_ext 0 u i) := by
  have hk := hasSum_sum (s := Finset.univ) (fun a _ => gradient_series h i B a)
  have H := (hk.mul_left (1/2 : ℝ)).add (potential_series h i B)
  rw [ordinaryAt,zero_mul,sub_zero,Finset.sum_comm]
  refine H.congr_fun fun m => ?_
  simp only [slice_energy h,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem particle (h : SmoothState u)
    (hz : ∀ s x, (∃ i, ‖x i‖ ≤ innerRadius) → u.value s x = 0)
    (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n)) :
    floorE * formMass u + 2 * (loss * (formMass u / ((n+1 : ℕ) : ℝ))) ≤
      ordinaryAt V_ext 0 u i := by
  have hm : Tendsto (fun t : Finset ι => ∑ m ∈ t, ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2)
      atTop (𝓝 (formMass u)) := mass_series h i B
  have he : Tendsto (fun t : Finset ι => ∑ m ∈ t, ∑ σ,
      ordinary V_ext 0 (sliceFn i u.value (B m) σ))
      atTop (𝓝 (ordinaryAt V_ext 0 u i)) := energy_series h i B
  refine le_of_tendsto_of_tendsto ((hm.const_mul floorE).add_const _) he
    (Eventually.of_forall fun t => ?_)
  have H := Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
    spin_estimate h hz i σ B.orthonormal t
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  dsimp only
  rw [Finset.sum_comm,Finset.sum_comm (s := t) (t := Finset.univ)]
  exact H

end Series

private theorem occupation (h : SmoothState u)
    (hz : ∀ s x, (∃ i, ‖x i‖ ≤ innerRadius) → u.value s x = 0) :
    (((n+1 : ℕ):ℝ) * floorE + 2 * loss) * formMass u ≤ ∑ i, ordinaryAt V_ext 0 u i := by
  obtain ⟨w,B,hB⟩ := exists_hilbertBasis ℂ (TailL2 n)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hsep : MeasureTheory.IsSeparable (sitesMeasure n) := isSeparable_of_sigmaFinite (sitesMeasure n)
  have hsc : SecondCountableTopology (TailL2 n) := Lp.SecondCountableTopology
  have : Countable w :=
    OAI.Coulomb.orthonormal_subtype_countable (hB ▸ B.orthonormal)
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => particle h hz i B
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  refine le_trans (le_of_eq ?_) H
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  field_simp

private def fraction (r : ℝ) := (14/25)/(r + 14/25)

private lemma split_two (x y : Space) (h : x ≠ y) :
    fraction ‖x‖ * fraction ‖y‖ / (14/25) ≤ 1 / ‖x - y‖ := by
  have hxy := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  unfold fraction
  field_simp
  nlinarith [norm_sub_le x y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

private lemma split_algebra (v : Fin N → ℝ) :
    (∑ i, (5 * v i - v i ^ 2 / 2) / (14/25)) - 625/28 ≤
      (1/2 : ℝ) * ∑ i, ∑ j, if i ≠ j then v i * v j / (14/25) else 0 := by
  have he (i : Fin N) :
      (∑ j, if i ≠ j then v i * v j / (14/25) else 0) =
        v i * (∑ j, v j) / (14/25) - v i ^ 2 / (14/25) := by
    rw [Finset.mul_sum, Finset.sum_div]
    have he' (j : Fin N) : (if i ≠ j then v i * v j / (14/25) else 0) =
        v i * v j / (14/25) - (if i = j then v i ^ 2 / (14/25) else 0) := by
      by_cases hij : i = j <;> simp [hij, sq]
    simp_rw [he']
    simp [Finset.sum_sub_distrib]
  simp_rw [he]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
  nlinarith [sq_nonneg ((∑ i, v i) - 5)]

theorem pair_split (x : Configuration N) (hx : Function.Injective x) :
    (∑ i, screening ‖x i‖) - 625/28 ≤
      ∑ i, ∑ j, if i < j then 1 / ‖x i - x j‖ else 0 := by
  rw [sum_pairs_half (fun i j => 1 / ‖x i - x j‖)
    (by intro i j; rw [norm_sub_rev])]
  refine (split_algebra (fun i => fraction ‖x i‖)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · exact split_two _ _ (hx.ne h)
  · exact le_rfl

private lemma potential_lower (x : Configuration N) (hx : Function.Injective x)
    (z : ℂ) (hz : (∃ i, ‖x i‖ ≤ innerRadius) → z = 0) :
    (∑ i, V_ext ‖x i‖ * ‖z‖^2) ≤
      -(9 * ∑ i, ‖z‖^2 / ‖x i‖) +
      1/2 * (∑ i, ∑ j, if i ≠ j then ‖z‖^2 / ‖x i - x j‖ else 0) + 625/28 * ‖z‖^2 := by
  by_cases h : ∃ i, ‖x i‖ ≤ innerRadius
  · simp [hz h]
  push Not at h
  have hp := pair_split x hx
  rw [sum_pairs_half (fun i j => 1 / ‖x i - x j‖)
    (by intro i j; rw [norm_sub_rev])] at hp
  have he : (∑ i, V_ext ‖x i‖) ≤
      -(9 * ∑ i, 1/‖x i‖) +
      1/2 * (∑ i, ∑ j, if i ≠ j then 1/‖x i - x j‖ else 0) + 625/28 := by
    simp only [V_ext,max_eq_left (h _).le, neg_div,show ∀ r : ℝ, 9/r = 9*(1/r) by
      intro r; ring,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
    linarith only [hp]
  have hw := mul_le_mul_of_nonneg_right he (sq_nonneg ‖z‖)
  rw [add_mul,add_mul,neg_mul,mul_assoc 9,mul_assoc (1/2 : ℝ)] at hw
  simpa only [Finset.sum_mul,ite_mul,zero_mul,div_mul_eq_mul_div,one_mul] using hw

private lemma spin_lower (h : SmoothState u)
    (hz : ∀ s x, (∃ i, ‖x i‖ ≤ innerRadius) → u.value s x = 0) (s : Spins (n+1)) :
    1/2 * (∑ i, ∑ a, ∫ x, ‖u.gradient s i a x‖^2) +
      (∑ i, ∫ x, V_ext ‖x i‖ * ‖u.value s x‖^2) ≤
    (∫ x, quantumEnergyDensity 9 u s x) + 625/28 * ∫ x, ‖u.value s x‖^2 := by
  have hg (i a) := (h.sobolev.2.1 s i a).norm.integrable_sq
  have hk (i) := integrable_finsetSum Finset.univ fun a _ => hg i a
  have hp (i : Fin (n+1)) : Integrable (fun x => V_ext ‖x i‖ * ‖u.value s x‖^2) :=
    weighted_integrable (h.smooth s).continuous (h.compact s)
      (V_cont.comp (continuous_apply i).norm)
  have hi := (integrable_finsetSum Finset.univ fun i _ => hk i).const_mul (1/2:ℝ)
  have hj := integrable_finsetSum Finset.univ fun i _ => hp i
  have hm := (h.sobolev.1 s).norm.integrable_sq.const_mul (625/28:ℝ)
  have he := h.sobolev.quantumEnergyDensity_integrable 9 s
  have hd : ∀ᵐ x : Configuration (n+1), ∀ i j, i ≠ j → x i ≠ x j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (configuration_pair_ne i j)
  have H : (∫ x, 1/2 * (∑ i, ∑ a, ‖u.gradient s i a x‖^2) +
      ∑ i, V_ext ‖x i‖ * ‖u.value s x‖^2) ≤
      ∫ x, quantumEnergyDensity 9 u s x + 625/28 * ‖u.value s x‖^2 := by
    refine integral_mono_ae (hi.add hj) (he.add hm) ?_
    filter_upwards [hd] with x hx
    have hw := potential_lower x (fun i j hij => by_contra fun hne => hx i j hne hij)
      _ (hz s x)
    unfold quantumEnergyDensity
    linarith only [hw]
  rw [integral_add hi hj,integral_add he hm,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun i _ => hk i),integral_finsetSum _ (fun i _ => hp i)] at H
  simp_rw [integral_finsetSum _ (fun a _ => hg _ a)] at H
  exact H

theorem form_comparison (h : SmoothState u)
    (hz : ∀ s x, (∃ i, ‖x i‖ ≤ innerRadius) → u.value s x = 0) :
    (∑ i, ordinaryAt V_ext 0 u i) ≤ formEnergy 9 u + 625/28 * formMass u := by
  simp only [ordinaryAt,zero_mul,sub_zero,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i s => ∫ x, V_ext ‖x i‖ * ‖u.value s x‖^2),
    formEnergy_eq_density h.sobolev,formMass, Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => spin_lower h hz s

theorem smooth_lower {u : FormVector 13} (h : SmoothState (n := 12) u)
    (hz : ∀ s x, (∃ i, ‖x i‖ ≤ innerRadius) → u.value s x = 0) :
    (-111239/1400) * formMass u ≤ formEnergy 9 u := by
  have he := (occupation h hz).trans (form_comparison h hz)
  have hval : ((12+1:ℕ):ℝ) * floorE + 2 * loss = -11427/200 := by
    norm_num [floorE,loss,deficit,sLevels,pLevels]
  rw [hval] at he
  linarith only [he]

-- The buffer b - innerRadius is fixed throughout the mollifier limit.
-- Only after that limit can the dilation shrink to the identity.
private theorem smoothed_lower {u : FormVector 13} (hu : SobolevFermion u)
    {R b : ℝ} (hc : SupportedInBox u R) (hb : innerRadius < b)
    (hs : ∀ s, ∀ᵐ x, (∃ i, ‖x i‖ ≤ b) → u.value s x = 0) :
    (-111239/1400) * formMass u ≤ formEnergy 9 u := by
  have hv (m : ℕ) := mollifyFermion_sobolev m hu hc
  have ht := mollifyFermion_strongH1 hu
  have hm : Tendsto mollifierRadius atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine le_of_tendsto_of_tendsto ((ht.mass hv hu).const_mul _) (ht.energy hv hu 9) ?_
  filter_upwards [hm.eventually (gt_mem_nhds (sub_pos.mpr hb))] with m h
  refine smooth_lower ⟨hv m,mollifyFermion_smooth m hu,mollifyFermion_compact m hc,
    mollifyFermion_derivative m hu⟩ ?_
  intro s x hx
  apply mollifyFermion_exterior h hs s x
  simpa only [sub_sub_cancel] using hx

private theorem compact_lower {u : FormVector 13} (hu : SobolevFermion u)
    {R : ℝ} (hc : SupportedInBox u R)
    (hs : ∀ s, ∀ᵐ x, (∃ i, ‖x i‖ ≤ innerRadius) → u.value s x = 0) :
    (-111239/1400) * formMass u ≤ formEnergy 9 u := by
  obtain ⟨hm,he⟩ := dilate_limit (by decide : 0 < 13) u 9
  refine le_of_tendsto_of_tendsto (hm.const_mul _) he ?_
  filter_upwards [eventually_mem_nhdsWithin] with c hc'
  change 1 < c at hc'
  have h0 := zero_lt_one.trans hc'
  exact smoothed_lower (dilateForm_sobolev h0 hu) (dilateForm_supportedInBox h0 hc)
    (lt_mul_of_one_lt_left radius_pos hc') (dilateForm_exterior h0 hs)

theorem form_lower {u : FormVector 13} (hu : SobolevFermion u)
    (hs : ∀ s, ∀ᵐ x, (∃ i, ‖x i‖ ≤ innerRadius) → u.value s x = 0) :
    (-111239/1400) * formMass u ≤ formEnergy 9 u := by
  refine le_of_tendsto_of_tendsto ((truncateForm_mass_tendsto hu).const_mul _)
    (truncateForm_energy_tendsto hu 9) (Eventually.of_forall fun k => ?_)
  have hc : SupportedInBox (truncateForm k u) (2 * truncationRadius k) := by
    intro s
    filter_upwards with x hx
    obtain ⟨i,hi⟩ := hx
    exact truncateForm_support k u s x i hi.le
  apply compact_lower (hu.truncate k) hc
  intro s
  filter_upwards [hs s] with x hx h
  change ((truncationMultiplier 13 k).value x : ℂ) * u.value s x = 0
  rw [hx h,mul_zero]

end Fluorine

theorem real_fluorine_exterior_form_lower :
    W4Ionization.Unconditional.ExteriorLower 9 (7/50) (-111239/1400) 13 := by
  intro G hs
  have he : ‖fermionGraphValue 13 G‖ ^ 2 = formMass (graphFormVector G) := by
    rw [graphValue_norm_sq, formMass]
    exact Finset.sum_congr rfl (fun s _ => lp_norm_sq (graphComponent s none G))
  rw [he]
  exact Fluorine.form_lower (graphFormVector_sobolev G) hs

end
end W4Ionization.Unconditional
