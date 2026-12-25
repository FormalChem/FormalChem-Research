module

public import FormalChemResearch.UniversalIonization.Spectral.RealAngularP1
public import FormalChemResearch.UniversalIonization.Spectral.RealExteriorIMS
public import FormalChemResearch.UniversalIonization.SecondPeriod.FluorineExteriorBridge

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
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

theorem dilate_limit (hn : 0 < N) (u : FormVector N) (Z : ℝ) :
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

lemma radius_pos : 0 < innerRadius := by norm_num [innerRadius]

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

def ray (p : ℝ → ℂ) (r : ℝ) := r • p r

theorem ray_smooth (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (ray p) :=
  contDiff_id.smul hp

def state (a : ℂ →L[ℝ] ℝ) (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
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

theorem high (p : ℝ → ℂ) (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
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

def mixed (ell : ℕ) (x y : RadialState) (r : ℝ) :=
  x.val.2 r * y.val.2 r / 2 + potential ell r * x.val.1 r * y.val.1 r

private lemma mixed_int (ell : ℕ) (x y : RadialState) :
    IntegrableOn (mixed ell x y) (Ioi innerRadius) := by
  have h := (((radialDensity_integrable ell 0 (x+y)).sub
    (radialDensity_integrable ell 0 x)).sub (radialDensity_integrable ell 0 y)).const_mul (1/2 : ℝ)
  exact h.congr (Eventually.of_forall fun r => by
    simp only [Pi.sub_apply,SecondPeriod.FluorineExterior.radialDensity,mixed,
      Submodule.coe_add,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring)

def pairing (ell : ℕ) (w : ℝ) (x y : RadialState) :=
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

def part (a : ℂ →L[ℝ] ℝ) (p : Profile) : Profile :=
  ⟨fun r => (a (p.val r) : ℂ), Complex.ofRealCLM.contDiff.comp (a.contDiff.comp p.property.1),
    p.property.2.1.comp_left (g := fun z => (a z : ℂ)) (by simp),
    fun r => by simp [p.property.2.2 r]⟩

def realProfile (p : Profile) : Prop := ∀ r, (p.val r).im = 0

private lemma part_real (a : ℂ →L[ℝ] ℝ) (p : Profile) : realProfile (part a p) :=
  fun _ => Complex.ofReal_im _

private lemma re_im (p : Profile) :
    p = part Complex.reCLM p + Complex.I • part Complex.imCLM p := by
  apply Subtype.ext
  funext r
  change p.val r = ((p.val r).re : ℂ) + Complex.I * ((p.val r).im : ℂ)
  rw [mul_comm,Complex.re_add_im]

lemma pair_real {f g : Space → ℂ} (hf : MemLp f 2) (hg : MemLp g 2)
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

def valid (p : Ray) : Prop := ∀ r, |r| ≤ innerRadius → p.val r = 0

def radial (a : ℂ →L[ℝ] ℝ) (p : Ray) (h : valid p) :=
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

def radialMap {W : Type} [AddCommGroup W] [Module ℝ W]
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
theorem projected {μ w : ℝ} (hμ : 0 ≤ μ) (hw : 0 < w)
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

def floorE : ℝ := -1813/1000
def sLevels : List ℚ := [-8683/1000,-2594/1000]
def pLevels : List ℚ := [-4857/1000]

lemma s_offset (i : ℕ) : offset floorE sLevels i ≤ 0 ∧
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

lemma p_offset (i : ℕ) : offset floorE pLevels i ≤ 0 ∧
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

lemma ordinary_shift (f : Space → ℂ) (τ : ℝ) :
    ordinary V_ext τ f = ordinary V_ext 0 f - τ * (∫ x, ‖f x‖^2) := by
  unfold ordinary Angular.shifted
  ring

variable {ι : Type} {n N : ℕ} {u : FormVector (n+1)}

lemma slice_zero (hz : ∀ s x, (∃ i, ‖x i‖ ≤ innerRadius) → u.value s x = 0)
    (i : Fin (n+1)) (e : TailL2 n) (σ : Fin 2) (x : Space) (hx : ‖x‖ ≤ innerRadius) :
    sliceFn i u.value e σ x = 0 := by
  unfold sliceFn
  apply integral_eq_zero_of_ae
  filter_upwards with y
  have he : (splitParticle i).symm ((σ,x),y) i = (σ,x) := by
    simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
  rw [joint,hz _ _ ⟨i,by rw [he]; exact hx⟩,mul_zero,Pi.zero_apply]

def loss := deficit floorE sLevels + 3 * deficit floorE pLevels

end Fluorine
end
end AtomicIonization.Unconditional
