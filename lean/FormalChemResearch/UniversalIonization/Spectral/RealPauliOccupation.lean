module

public import FormalChemResearch.UniversalIonization.Spectral.RealPauliOccupation.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Filter OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace
noncomputable section
variable {N n : ℕ} {v : FormVector N}
set_option maxHeartbeats 1100000
namespace Occupation
open scoped ComplexConjugate
variable {S : ℝ → ℝ}
section Slices
section Weighted
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [IsLocallyFiniteMeasure (volume : Measure Y)]
  {w : Y → ℂ} {F : Space × Y → ℂ}
private theorem partialIntegral_regular (hw : MemLp w 2)
    (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ (partialIntegral w F) ∧ HasCompactSupport (partialIntegral w F) ∧
    ∀ x u, fderiv ℝ (partialIntegral w F) x u =
      ∫ y, star (w y) * fderiv ℝ F (x,y) (u,0) := by
  let K := Prod.snd '' (tsupport F ∪ tsupport (fderiv ℝ F))
  have hk : IsCompact K := (hc.isCompact.union (hc.fderiv ℝ).isCompact).image continuous_snd
  have hW : IntegrableOn (fun y => star (w y)) K :=
    (hw.star.locallyIntegrable (by norm_num)).integrableOn_isCompact hk
  have he : partialIntegral w F = fun x => ∫ y in K, star (w y) • F (x,id y) := by
    funext x
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro y hy
    have hz : (x,y) ∉ tsupport F := fun h => hy ⟨(x,y),Or.inl h,rfl⟩
    simp [image_eq_zero_of_notMem_tsupport hz]
  refine ⟨he.symm ▸ Angular.smooth_integral hk hW continuous_id hf, ?_, ?_⟩
  · refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) ?_
    intro x hx
    apply integral_eq_zero_of_ae
    filter_upwards with y
    have hz : (x,y) ∉ tsupport F := fun h => hx ⟨(x,y),h,rfl⟩
    simp [image_eq_zero_of_notMem_tsupport hz]
  intro x u
  have hd : Continuous (fun y => Angular.firstPartial F (x,id y)) :=
    ((hf.continuous_fderiv (by simp)).clm_comp (continuous_const
      (y := ContinuousLinearMap.inl ℝ Space Y))).comp (continuous_const.prodMk continuous_id)
  rw [he,(Angular.integral_partial hk hW continuous_id hf x).fderiv,
    ContinuousLinearMap.integral_apply (hW.smul_continuousOn hd.continuousOn hk)]
  change (∫ y in K, star (w y) * (fderiv ℝ F (x,y) (u,0))) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz : (x,y) ∉ tsupport (fderiv ℝ F) := fun h => hy ⟨(x,y),Or.inr h,rfl⟩
  simp [image_eq_zero_of_notMem_tsupport hz]

end Weighted

variable {u : FormVector (n+1)}
structure SmoothState (u : FormVector (n+1)) : Prop where
  sobolev : SobolevFermion u
  smooth : ∀ s, ContDiff ℝ ∞ (u.value s)
  compact : ∀ s, HasCompactSupport (u.value s)
  deriv : ∀ s i a x, fderiv ℝ (u.value s) x (direction i a) = u.gradient s i a x

lemma SmoothState.grad_smooth (h : SmoothState u) (i : Fin (n+1)) (a : Fin 3) (s) :
    ContDiff ℝ ∞ (u.gradient s i a) := by
  simp_rw [show u.gradient s i a = _ from (funext (h.deriv s i a)).symm]
  exact (contDiff_infty_iff_fderiv.mp (h.smooth s)).2.clm_apply contDiff_const

lemma SmoothState.grad_compact (h : SmoothState u) (i : Fin (n+1)) (a : Fin 3) (s) :
    HasCompactSupport (u.gradient s i a) := by
  rw [← funext (h.deriv s i a)]
  exact ((h.compact s).fderiv ℝ).comp_left
    (g := fun L : Configuration (n+1) →L[ℝ] ℂ => L (direction i a)) rfl

private lemma fragment_regular (i : Fin (n+1))
    {v : Spins (n+1) → Configuration (n+1) → ℂ}
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hc : ∀ s, HasCompactSupport (v s))
    (σ : Fin 2) (s : Spins n) :
    ContDiff ℝ ∞ (fragment i v σ s) ∧ HasCompactSupport (fragment i v σ s) :=
  ⟨(hv _).comp (insertSpace i).contDiff,(hc _).comp_homeomorph (insertSpace i).toHomeomorph⟩

private lemma row_mem (i : Fin (n+1))
    {v : Spins (n+1) → Configuration (n+1) → ℂ}
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hc : ∀ s, HasCompactSupport (v s))
    (σ : Fin 2) (x : Space) :
    MemLp (fun y => joint v ((splitParticle i).symm ((σ,x),y))) 2 (sitesMeasure n) := by
  simp_rw [joint_fragment]
  have H (s : Spins n) : Continuous (fun y => fragment i v σ s (x,y)) :=
    (fragment_regular i hv hc σ s).1.continuous.comp (continuous_const.prodMk continuous_id)
  refine joint_mem (fun s => (H s).memLp_of_hasCompactSupport ?_) H
  refine HasCompactSupport.intro ((fragment_regular i hv hc σ s).2.isCompact.image continuous_snd) ?_
  exact fun y hy => image_eq_zero_of_notMem_tsupport fun hm => hy ⟨(x,y),hm,rfl⟩

def sliceFn (i : Fin (n+1)) (v : Spins (n+1) → Configuration (n+1) → ℂ)
    (e : TailL2 n) (σ : Fin 2) (x : Space) : ℂ :=
  ∫ y, star (e y) * joint v ((splitParticle i).symm ((σ,x),y)) ∂sitesMeasure n

private lemma slice_sum (i : Fin (n+1))
    {v : Spins (n+1) → Configuration (n+1) → ℂ}
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hc : ∀ s, HasCompactSupport (v s))
    (e : TailL2 n) (σ : Fin 2) :
    sliceFn i v e σ =
      fun x => ∑ s, partialIntegral (tailComponent e s) (fragment i v σ s) x := by
  funext x
  unfold sliceFn
  rw [site_integral (OAI.Coulomb.integrable_star_mul (Lp.memLp e) (row_mem i hv hc σ x))]
  simp_rw [joint_fragment]
  rfl

theorem SmoothState.slice_regular (h : SmoothState u) (i : Fin (n+1))
    (e : TailL2 n) (σ : Fin 2) :
    ContDiff ℝ ∞ (sliceFn i u.value e σ) ∧ HasCompactSupport (sliceFn i u.value e σ) ∧
    ∀ x a, lineDeriv ℝ (sliceFn i u.value e σ) x (spaceDirections a) =
      sliceFn i (fun s => u.gradient s i a) e σ x := by
  let P := fun s => partialIntegral (tailComponent e s) (fragment i u.value σ s)
  have H (s) := partialIntegral_regular (tail_mem e s)
    (fragment_regular i h.smooth h.compact σ s).1 (fragment_regular i h.smooth h.compact σ s).2
  rw [slice_sum i h.smooth h.compact]
  have hs : ContDiff ℝ ∞ (fun x => ∑ s, P s x) := ContDiff.sum (fun s _ => (H s).1)
  refine ⟨hs,?_,?_⟩
  · refine HasCompactSupport.intro (isCompact_iUnion (fun s => (H s).2.1.isCompact)) ?_
    intro x hx
    exact Finset.sum_eq_zero fun s _ => image_eq_zero_of_notMem_tsupport
      (fun hm => hx (Set.mem_iUnion.mpr ⟨s,hm⟩))
  intro x a
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) (A := P) (fun s _ =>
    ((H s).1.differentiable (by simp) x).hasFDerivAt)
  change lineDeriv ℝ (fun t => ∑ s, P s t) x (spaceDirections a) = _
  rw [(hd.hasLineDerivAt _).lineDeriv,sum_apply,
    slice_sum i (h.grad_smooth i a) (h.grad_compact i a)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(H s).2.2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  unfold fragment
  dsimp only
  rw [fderiv_comp _ ((h.smooth _).differentiable (by simp) _) (insertSpace i).differentiableAt,
    (insertSpace i).fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    insertSpace_dir,h.deriv]
  rfl

variable {ι : Type}
theorem finite_spin_occupation {Z β τ₀ θ τP : ℝ} (hβ : 0 < β) (hS : Continuous S)
    (ht : τ₀ ≤ θ) (htP : θ ≤ τP)
    (hlo : ∀ u, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    (h₁ : ∀ u, 0 ≤ radialFormComplex Z β S 1 τP u)
    (h : SmoothState u) (i : Fin (n+1)) (σ : Fin 2)
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι) :
    θ * (∑ m ∈ s, ∫ x, ‖sliceFn i u.value (e m) σ x‖^2) +
      (τ₀-θ)*(formMass u / ((n+1 : ℕ) : ℝ)) ≤
      ∑ m ∈ s, qBetaScreened Z β S (sliceFn i u.value (e m) σ) := by
  classical
  let f := fun m => sliceFn i u.value (e m) σ
  have H (m) := h.slice_regular i (e m) σ
  let v := fun m => project (H m).1 (H m).2.1
  let μ := formMass u / ((n+1 : ℕ) : ℝ)
  let ρ := (Fintype.equivFin s).symm
  have sum (g : ι → ℝ) : (∑ m, g (ρ m).val) = ∑ m ∈ s, g m := by
    rw [Finset.sum_subtype s (p := fun m => m ∈ s) (fun _ => Iff.rfl)]
    exact Equiv.sum_comp ρ (fun k => g k.val)
  have hp (p : Profile) (hn : ‖p‖ = 1) :
      ∑ m, ‖⟪p,v (ρ m).val⟫_ℂ‖^2 ≤ μ := by
    rw [sum (fun j => ‖⟪p,v j⟫_ℂ‖^2)]
    simp only [v,project_pair]
    exact spin_bound h.sobolev (fun t => (h.smooth t).continuous) i he s σ p hn
  have hR := radial_occupation hβ hS ht
    (show 0 ≤ μ from div_nonneg (formMass_nonneg u) (by positivity))
    hlo hQ (fun m => v (ρ m).val) hp
  rw [sum (fun j => ‖v j‖^2),sum (fun j => qBetaScreened Z β S (spatial (v j)))] at hR
  have hA (m) : θ * (∫ x, ‖f m x‖^2) + qBetaScreened Z β S (spatial (v m)) ≤
      qBetaScreened Z β S (f m) + θ * ‖v m‖^2 := by
    have h1 := Angular.angular_lower hβ hS h₁ (H m).1 (H m).2.1
    have h2 := (mul_le_mul_of_nonneg_right htP
      (integral_nonneg (fun x => sq_nonneg ‖Angular.angPart (f m) x‖))).trans h1
    rw [profile_mass]
    change θ * (∫ x, ‖f m x‖^2) + qBetaScreened Z β S (Angular.radialPart (f m)) ≤
      qBetaScreened Z β S (f m) + θ * ∫ x, ‖Angular.radialPart (f m) x‖^2
    unfold f at h2 ⊢
    rw [Angular.mass_orthogonal (H m).1 (H m).2.1,
      Angular.qBetaScreened_orthogonal Z β hS (H m).1 (H m).2.1]
    linarith
  have h' := Finset.sum_le_sum (s := s) fun m _ => hA m
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h'
  change θ * (∑ m ∈ s, ∫ x, ‖f m x‖^2) + (τ₀-θ)*μ ≤ ∑ m ∈ s, qBetaScreened Z β S (f m)
  linarith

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

private theorem nuclear_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2 / ‖x‖)
      (∑ s, ∫ x, ‖u.value s x‖^2 / ‖x i‖) := by
  have hi (s) : Integrable fun x => ‖x i‖⁻¹ * ‖u.value s x‖^2 := by
    simpa only [div_eq_mul_inv, mul_comm] using nuclear_integrable i (h.sobolev.1 s)
      (h.sobolev.2.1 s i) (h.sobolev.2.2.1 s i)
  simpa only [div_eq_mul_inv, mul_comm] using
    (weighted_parseval i B (fun s => (h.smooth s).continuous) h.compact
      (w := fun x => ‖x‖⁻¹) (by fun_prop) (fun _ => by positivity) hi).2

private theorem potential_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) (hS : Continuous S) :
    HasSum (fun m => ∑ σ, ∫ x, S ‖x‖ * ‖sliceFn i u.value (B m) σ x‖^2)
      (∑ s, ∫ x, S ‖x i‖ * ‖u.value s x‖^2) := by
  let w := fun x : Space => max (S ‖x‖) 0
  let v := fun x : Space => max (-S ‖x‖) 0
  have hw : Continuous w := by unfold w; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  obtain ⟨iw,sw⟩ := value_series h i B hw (fun _ => le_max_right _ _)
  obtain ⟨iv,sv⟩ := value_series h i B hv (fun _ => le_max_right _ _)
  have he (x : Space) (a : ℝ) : w x * a - v x * a = S ‖x‖ * a := by
    rw [← sub_mul]
    unfold w v
    congr 1
    rcases le_total 0 (S ‖x‖) with hx | hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_sub,neg_neg]
  have htop : (∑ s, ∫ x, w (x i)*‖u.value s x‖^2) -
      (∑ s, ∫ x, v (x i)*‖u.value s x‖^2) = ∑ s, ∫ x, S ‖x i‖ * ‖u.value s x‖^2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hw' := weighted_integrable (h.smooth s).continuous (h.compact s) (hw.comp (continuous_apply i))
    have hv' := weighted_integrable (h.smooth s).continuous (h.compact s) (hv.comp (continuous_apply i))
    simp only [Function.comp_def] at hw' hv'
    rw [← integral_sub hw' hv']
    simp_rw [he]
  rw [← htop]
  refine (sw.sub sv).congr_fun fun m => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_sub (iw m σ) (iv m σ)]
  simp_rw [he]

def K (β : ℝ) (a : Fin 3) (x : Space) (g d : ℂ) :=
  (Real.sqrt (β + ‖x‖^2) : ℂ) * d + ((x a / Real.sqrt (β + ‖x‖^2) : ℝ) : ℂ) * g

def correction (β : ℝ) (a : Fin 3) (x : Space) :=
  (x a)^2 / (β+‖x‖^2)

def weightedGradient (u : FormVector (n+1)) (β : ℝ) (i : Fin (n+1)) (a : Fin 3)
    (s : Spins (n+1)) (x : Configuration (n+1)) :=
  K β a (x i) (u.value s x) (u.gradient s i a x)

private theorem weightedGradient_regular (h : SmoothState u) {β : ℝ} (hβ : 0 < β)
    (i : Fin (n+1)) (a : Fin 3) (s) :
    Continuous (weightedGradient u β i a s) ∧ HasCompactSupport (weightedGradient u β i a s) := by
  have h1 := (h.smooth s).continuous
  have h2 := (h.grad_smooth i a s).continuous
  constructor
  · unfold weightedGradient K
    fun_prop (disch := intros; positivity)
  refine HasCompactSupport.intro ((h.compact s).isCompact.union (h.grad_compact i a s).isCompact) ?_
  intro x hx
  rw [Set.mem_union,not_or] at hx
  simp [weightedGradient,K,image_eq_zero_of_notMem_tsupport hx.1,
    image_eq_zero_of_notMem_tsupport hx.2]

private lemma weightedGradient_slice (h : SmoothState u) (β : ℝ)
    (i : Fin (n+1)) (a : Fin 3) (e : TailL2 n) (σ : Fin 2) (x : Space) :
    sliceFn i (weightedGradient u β i a) e σ x =
      K β a x (sliceFn i u.value e σ x) (lineDeriv ℝ (sliceFn i u.value e σ) x (spaceDirections a)) := by
  rw [(h.slice_regular i e σ).2.2]
  let c := (Real.sqrt (β + ‖x‖^2) : ℂ)
  let d := ((x a / Real.sqrt (β + ‖x‖^2) : ℝ) : ℂ)
  have i1 := (OAI.Coulomb.integrable_star_mul (Lp.memLp e)
    (row_mem i (h.grad_smooth i a) (h.grad_compact i a) σ x)).const_mul c
  have i2 := (OAI.Coulomb.integrable_star_mul (Lp.memLp e)
    (row_mem i h.smooth h.compact σ x)).const_mul d
  unfold sliceFn K
  rw [← integral_const_mul,← integral_const_mul,← integral_add i1 i2]
  apply integral_congr_ae
  filter_upwards with y
  have he : ((splitParticle i).symm ((σ,x),y) i).2 = x := by
    simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
  simp only [joint,weightedGradient, K,he,c,d]
  ring

private theorem kinetic_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) {β : ℝ} (hβ : 0 < β) (a : Fin 3) :
    HasSum (fun m => ∑ σ, ∫ x, betaKinetic β x a (sliceFn i u.value (B m) σ x)
      (lineDeriv ℝ (sliceFn i u.value (B m) σ) x (spaceDirections a)))
      (∑ s, ∫ x, betaKinetic β (x i) a (u.value s x) (u.gradient s i a x)) := by
  let G := weightedGradient u β i a
  have hG (s) := weightedGradient_regular h hβ i a s
  have hIG (s) : Integrable (fun x => ‖G s x‖^2) :=
    ((hG s).1.memLp_of_hasCompactSupport (hG s).2).norm.integrable_sq
  have hk := weighted_parseval i B (g := G) (fun s => (hG s).1) (fun s => (hG s).2)
    (w := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun s => by simpa using hIG s)
  simp only [one_mul] at hk
  have hW : Continuous (correction β a) := by
    unfold correction
    fun_prop (disch := intros; positivity)
  obtain ⟨iC,sC⟩ := value_series h i B hW (fun x => by unfold correction; positivity)
  have htop : (∑ s, ∫ x, ‖G s x‖^2) -
      (∑ s, ∫ x, correction β a (x i) * ‖u.value s x‖^2) =
      ∑ s, ∫ x, betaKinetic β (x i) a (u.value s x) (u.gradient s i a x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hC := weighted_integrable (h.smooth s).continuous (h.compact s)
      (hW.comp (continuous_apply i))
    simp only [Function.comp_def] at hC
    rw [← integral_sub (hIG s) hC]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (betaKinetic_sqrt hβ (x i) a (u.value s x) (u.gradient s i a x)).symm)
  rw [← htop]
  refine (hk.2.sub sC).congr_fun fun m => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_sub (hk.1 m σ) (iC m σ)]
  unfold G
  simp_rw [weightedGradient_slice h, betaKinetic_sqrt hβ]
  rfl

private theorem energy_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) (Z : ℝ) {β : ℝ} (hβ : 0 < β) (hS : Continuous S) :
    HasSum (fun m => ∑ σ, qBetaScreened Z β S (sliceFn i u.value (B m) σ))
      (qBetaScreenedAt Z β S u i) := by
  have hk := hasSum_sum (s := Finset.univ) (fun a _ => kinetic_series h i B hβ a)
  have H := (((hk.mul_left (1/2 : ℝ)).sub
    ((nuclear_series h i B).mul_left (Z*β))).add (potential_series h i B hS))
  unfold qBetaScreenedAt qBetaAt
  rw [Finset.sum_comm]
  refine H.congr_fun fun m => ?_
  simp only [qBetaScreened,qBeta,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The limit is over all finite subsets of the tail basis. In particular it
covers every increasing exhaustive sequence, even if the tail is finite. -/
theorem particle_occupation {Z β τ₀ θ τP : ℝ} (hβ : 0 < β) (hS : Continuous S)
    (ht : τ₀ ≤ θ) (htP : θ ≤ τP)
    (hlo : ∀ u, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    (h₁ : ∀ u, 0 ≤ radialFormComplex Z β S 1 τP u)
    (h : SmoothState u) (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n)) :
    θ * formMass u + 2 * ((τ₀-θ)*(formMass u / ((n+1 : ℕ) : ℝ))) ≤
      qBetaScreenedAt Z β S u i := by
  have hm : Tendsto (fun s : Finset ι => ∑ m ∈ s, ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2)
      atTop (𝓝 (formMass u)) := mass_series h i B
  have he : Tendsto (fun s : Finset ι => ∑ m ∈ s, ∑ σ,
      qBetaScreened Z β S (sliceFn i u.value (B m) σ))
      atTop (𝓝 (qBetaScreenedAt Z β S u i)) := energy_series h i B Z hβ hS
  refine le_of_tendsto_of_tendsto ((hm.const_mul θ).add_const _) he
    (Eventually.of_forall fun s => ?_)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
    finite_spin_occupation hβ hS ht htP hlo hQ h₁ h i σ B.orthonormal s)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  dsimp only
  rw [Finset.sum_comm,Finset.sum_comm (s := s) (t := Finset.univ)]
  exact H

end Slices

theorem smooth_occupation {Z β τ₀ θ τP : ℝ} (hβ : 0 < β) (hS : Continuous S)
    (ht : τ₀ ≤ θ) (htP : θ ≤ τP)
    (hlo : ∀ u, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    (h₁ : ∀ u, 0 ≤ radialFormComplex Z β S 1 τP u)
    {u : FormVector (n+1)} (h : SmoothState u) :
    (((n+1 : ℕ) : ℝ)*θ + 2*(τ₀-θ)) * formMass u ≤
      ∑ i, qBetaScreenedAt Z β S u i := by
  obtain ⟨w,B,hB⟩ := exists_hilbertBasis ℂ (TailL2 n)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hsep : MeasureTheory.IsSeparable (sitesMeasure n) := isSeparable_of_sigmaFinite (sitesMeasure n)
  have hsc : SecondCountableTopology (TailL2 n) := Lp.SecondCountableTopology
  have : Countable w :=
    OAI.Coulomb.orthonormal_subtype_countable (hB ▸ B.orthonormal)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    particle_occupation hβ hS ht htP hlo hQ h₁ h i B)
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  refine le_trans (le_of_eq ?_) H
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  field_simp

end Occupation

/-- One exceptional spatial orbital with two possible spin states. Compact
support suffices for a continuous screen, without a global size bound. -/
theorem s_channel_occupation {Z β τ₀ θ τP : ℝ} {S : ℝ → ℝ} (hβ : 0 < β)
    (hS : Continuous S) (ht : τ₀ ≤ θ) (htP : θ ≤ τP)
    (hlo : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    (h₁ : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 1 τP u)
    (u : fermionGraph (n+1)) {R : ℝ} (hs : SupportedInBox (graphFormVector u) R) :
    (((n+1 : ℕ) : ℝ)*θ + 2*(τ₀-θ)) * ‖fermionGraphValue (n+1) u‖^2 ≤
      ∑ i, qBetaScreenedAt Z β S (graphFormVector u) i :=
  screened_lower_of_smooth Z β _ hS u hs (fun _ hv hc hk hd =>
    Occupation.smooth_occupation hβ hS ht htP hlo hQ h₁ ⟨hv,hc,hk,hd⟩)

theorem s_channel_occupation_cutState {Z β τ₀ θ τP : ℝ} {S : ℝ → ℝ} (hβ : 0 < β)
    (hS : Continuous S) (ht : τ₀ ≤ θ) (htP : θ ≤ τP)
    (hlo : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    (h₁ : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 1 τP u)
    (F : fermionGraph (n+1)) (k : ℕ) :
    (((n+1 : ℕ) : ℝ)*θ + 2*(τ₀-θ)) * ‖fermionGraphValue (n+1) (cutState F k)‖^2 ≤
      qBetaScreenedSum Z β S (cutState F k) := by
  apply s_channel_occupation hβ hS ht htP hlo hQ h₁ _ (R := 2 * truncationRadius k)
  intro s
  filter_upwards [cut_support F k s] with x hx h
  obtain ⟨i,hi⟩ := h
  exact (hx (fun h => hi.not_ge (h i))).1

end
end AtomicIonization.Unconditional
