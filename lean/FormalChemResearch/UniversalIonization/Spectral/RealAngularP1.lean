module

public import FormalChemResearch.UniversalIonization.Spectral.RealAngularP1.Part03

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Filter Set OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
namespace MultiLevel
open SecondPeriod (ChannelBounds OccupationBounds occupationLower)
variable {index : ℝ → ℕ → ℝ → ℕ∞} {β θ : ℚ} {ell : ℕ} {levels : List ℚ}
open Occupation
open OAI.Coulomb (inner_toLp_complex norm_toLp_sq_complex integrable_star_mul)
open scoped ComplexConjugate
variable {S : ℝ → ℝ} {Z : ℝ} {ι : Type} {n N : ℕ} {u : FormVector (n+1)}
open Angular (pSpatial)
variable {s p : List ℚ}
section Series
variable [Countable ι]
theorem particle_sp (hβ : 0 < (β:ℝ)) (hS : Continuous S)
    (hs : ChannelBounds (screenedIndex Z S) β θ 0 s)
    (hp : ChannelBounds (screenedIndex Z S) β θ 1 p)
    (h₂ : ∀ v, 0 ≤ radialFormComplex Z β S 2 θ v)
    (h : SmoothState u) (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n)) :
    θ * formMass u + 2 * ((deficit θ s + 3*deficit θ p)*(formMass u / ((n+1 : ℕ) : ℝ))) ≤
      qBetaScreenedAt Z β S u i := by
  have hm : Tendsto (fun t : Finset ι => ∑ m ∈ t, ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2)
      atTop (𝓝 (formMass u)) := mass_series h i B
  have he : Tendsto (fun t : Finset ι => ∑ m ∈ t, ∑ σ,
      qBetaScreened Z β S (sliceFn i u.value (B m) σ))
      atTop (𝓝 (qBetaScreenedAt Z β S u i)) := energy_series h i B Z hβ hS
  refine le_of_tendsto_of_tendsto ((hm.const_mul (θ:ℝ)).add_const _) he
    (Eventually.of_forall fun t => ?_)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
    finite_spin hβ hS hs hp h₂ h i σ B.orthonormal t)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  dsimp only
  rw [Finset.sum_comm,Finset.sum_comm (s := t) (t := Finset.univ)]
  exact H

end Series

theorem smooth_sp (hβ : 0 < (β:ℝ)) (hS : Continuous S)
    (hs : ChannelBounds (screenedIndex Z S) β θ 0 s)
    (hp : ChannelBounds (screenedIndex Z S) β θ 1 p)
    (h₂ : ∀ v, 0 ≤ radialFormComplex Z β S 2 θ v)
    (h : SmoothState u) :
    occupationLower (n+1) θ s p * formMass u ≤ ∑ i, qBetaScreenedAt Z β S u i := by
  obtain ⟨w,B,hB⟩ := exists_hilbertBasis ℂ (TailL2 n)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hsep : MeasureTheory.IsSeparable (sitesMeasure n) := isSeparable_of_sigmaFinite (sitesMeasure n)
  have hsc : SecondCountableTopology (TailL2 n) := Lp.SecondCountableTopology
  have : Countable w :=
    OAI.Coulomb.orthonormal_subtype_countable (hB ▸ B.orthonormal)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => particle_sp hβ hS hs hp h₂ h i B)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  refine le_trans (le_of_eq ?_) H
  change (((n+1:ℕ):ℝ)*θ + 2*deficit θ s + 6*deficit θ p) * formMass u = _
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  field_simp
  ring

end MultiLevel

open SecondPeriod (ChannelBounds OccupationBounds occupationLower)

theorem radial_nonneg_of_index_zero {Z β τ : ℝ} {S : ℝ → ℝ} {ell : ℕ}
    (h : screenedIndex Z S β ell τ = 0) (u : RadialTestComplex) :
    0 ≤ radialFormComplex Z β S ell τ u := by
  by_contra! hu
  have hs (a : ℂ) : radialFormComplex Z β S ell τ (a • u) =
      ‖a‖^2 * radialFormComplex Z β S ell τ u := by
    unfold radialFormComplex
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [radialDensity,Submodule.coe_smul_of_tower,Pi.smul_apply,deriv_const_smul a
      (u.property.1.differentiable (by simp) r),norm_smul,mul_pow]
    ring
  have h0 : u ≠ 0 := by
    have hz := hs 0
    simp only [zero_smul,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at hz
    intro he
    exact hu.ne ((congrArg (radialFormComplex Z β S ell τ) he).trans hz)
  let V := Submodule.span ℂ {u}
  have hn : ∀ x : V, x ≠ 0 → radialFormComplex Z β S ell τ x.val < 0 := by
    intro x hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp x.property
    have hne : a ≠ 0 := by
      intro hz
      apply hx
      exact Subtype.ext (ha.symm.trans (by rw [hz,zero_smul]; rfl))
    rw [← ha,hs]
    exact mul_neg_of_pos_of_neg (by positivity) hu
  have hi : (Module.finrank ℂ V : ℕ∞) ≤ screenedIndex Z S β ell τ :=
    le_iSup_of_le V (le_iSup_of_le (FiniteDimensional.span_singleton ℂ u)
      (le_iSup_of_le hn le_rfl))
  rw [h,show Module.finrank ℂ V = 1 from finrank_span_singleton h0] at hi
  norm_num at hi

variable {n : ℕ} {Z : ℝ} {S : ℝ → ℝ} {β floor : ℚ} {s p : List ℚ}

/-- Only the d-channel floor is required in addition to the two finite lists. -/
theorem sp_channel_occupation_of_channels (hβ : 0 < β) (hS : Continuous S)
    (hs : ChannelBounds (screenedIndex Z S) β floor 0 s)
    (hp : ChannelBounds (screenedIndex Z S) β floor 1 p)
    (h₂ : ∀ v : RadialTestComplex, 0 ≤ radialFormComplex Z β S 2 floor v)
    (u : fermionGraph (n+1)) {R : ℝ} (hbox : SupportedInBox (graphFormVector u) R) :
    occupationLower (n+1) floor s p * ‖fermionGraphValue (n+1) u‖^2 ≤
      ∑ i, qBetaScreenedAt Z β S (graphFormVector u) i :=
  screened_lower_of_smooth Z β _ hS u hbox (fun _ hv hc hk hd =>
    MultiLevel.smooth_sp (Rat.cast_pos.mpr hβ) hS hs hp h₂ ⟨hv,hc,hk,hd⟩)

/-- Each radial s deficit occurs twice and each radial p deficit six times. -/
theorem sp_channel_occupation (hβ : 0 < β) (hS : Continuous S)
    (hb : OccupationBounds (screenedIndex Z S) β floor s p)
    (u : fermionGraph (n+1)) {R : ℝ} (hbox : SupportedInBox (graphFormVector u) R) :
    occupationLower (n+1) floor s p * ‖fermionGraphValue (n+1) u‖^2 ≤
      ∑ i, qBetaScreenedAt Z β S (graphFormVector u) i :=
  sp_channel_occupation_of_channels hβ hS hb.1 hb.2.1
    (radial_nonneg_of_index_zero (hb.2.2 2 le_rfl)) u hbox

theorem sp_channel_occupation_cutState (hβ : 0 < β) (hS : Continuous S)
    (hb : OccupationBounds (screenedIndex Z S) β floor s p)
    (F : fermionGraph (n+1)) (k : ℕ) :
    occupationLower (n+1) floor s p * ‖fermionGraphValue (n+1) (cutState F k)‖^2 ≤
      qBetaScreenedSum Z β S (cutState F k) := by
  apply sp_channel_occupation hβ hS hb _ (R := 2 * truncationRadius k)
  intro s
  filter_upwards [cut_support F k s] with x hx h
  obtain ⟨i,hi⟩ := h
  exact (hx (fun h => hi.not_ge (h i))).1

export Angular (sphere_poincare_six pAvg pProject pPart highPart sp_decomposition
  p_radial_identity highPart_data sp_mass_orthogonal sp_q_orthogonal angular_lower_two sp_lower)

namespace Angular
open Occupation

/- Subtraction of two weighted identities cancels the radial drift and leaves
the ordinary Dirichlet integral. V may be any continuous extension from the
exterior, since the inner ball is a zero set for every projected profile. -/

def ordinary (V : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ) :=
  shifted 0 2 V τ f - shifted 0 1 (fun _ => 0) 0 f

def ordinaryRay (V : ℝ → ℝ) (ell : ℕ) (τ : ℝ) (p : ℝ → ℂ) :=
  ∫ r in Ioi (0:ℝ), rayEnergy 0 2 V ell τ p r - rayEnergy 0 1 (fun _ => 0) ell 0 p r

variable {V : ℝ → ℝ} {f : Space → ℂ} {D : Space → Deriv3}

theorem ordinary_eq (hV : Continuous V) (τ : ℝ) (h : Regular f D) :
    ordinary V τ f = ∫ x, (∑ a, ‖lineDeriv ℝ f x (spaceDirections a)‖^2)/2 +
      (V ‖x‖ - τ) * ‖f x‖^2 := by
  obtain ⟨hi,he⟩ := h.energy_integral 0 2 hV τ
  obtain ⟨hj,hj'⟩ := h.energy_integral 0 1 (S := fun _ => 0) continuous_const 0
  rw [ordinary,shifted,shifted,← he,← hj',← integral_sub hi hj]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x : Space, x ≠ 0 by rw [ae_iff]; simp] with x hx
  simp only [energyDensity_eq, (h.line x hx _).lineDeriv]
  ring

theorem ordinaryRay_eq (hV : Continuous V) (ell : ℕ) (τ : ℝ)
    {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    ordinaryRay V ell τ p =
      ∫ r in Ioi (0:ℝ), ‖deriv (fun t : ℝ => t • p t) r‖^2 / 2 +
        (ell*((ell:ℝ)+1)/(2*r^2) + V r - τ) * ‖r • p r‖^2 := by
  let B := fun r : ℝ => r/2 * ‖p r‖^2
  let G := fun r : ℝ => ‖p r‖^2/2 + r * ⟪p r,deriv p r⟫_ℝ
  have hv := hp.continuous
  have hd := hp.continuous_deriv (by simp)
  have hb : Continuous B := by unfold B; fun_prop
  have hg : IntegrableOn G (Ioi 0) := by
    apply Integrable.integrableOn
    apply Continuous.integrable_of_hasCompactSupport (by unfold G; fun_prop)
    refine HasCompactSupport.intro hc.isCompact ?_
    intro r hr
    simp [G,image_eq_zero_of_notMem_tsupport hr]
  have ht : Tendsto B atTop (𝓝 0) := by
    obtain ⟨R,hR⟩ := hc.isCompact.bddAbove
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    simp [B,image_eq_zero_of_notMem_tsupport (show r ∉ tsupport p from
      fun hm => hr.not_ge (hR hm))]
  have hd' (r : ℝ) (_ : 0 < r) : HasDerivAt B (G r) r := by
    convert! ((hasDerivAt_id' r).div_const 2).mul
      (hp.differentiable (by simp) r).hasDerivAt.norm_sq using 1
    unfold G
    ring
  have H := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f' := G) hb.continuousWithinAt hd' hg ht
  rw [show B 0 = 0 by simp [B],sub_zero] at H
  have hi := (rayEnergy_integrable 0 2 hV ell τ hp hc).integrableOn (s := Ioi 0)
  have hj := (rayEnergy_integrable 0 1 (S := fun _ => 0) continuous_const ell 0 hp hc).integrableOn
    (s := Ioi 0)
  conv_lhs => rw [← add_zero (ordinaryRay V ell τ p),← H,ordinaryRay,← integral_add (hi.sub' hj) hg]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  have he : HasDerivAt (fun t : ℝ => t • p t) (r • deriv p r + (1:ℝ) • p r) r :=
    (hasDerivAt_id' r).smul (hp.differentiable (by simp) r).hasDerivAt
  rw [he.deriv,one_smul,norm_add_sq_real,real_inner_smul_left,real_inner_comm (p r) (deriv p r)]
  simp only [rayEnergy,rayKinetic,G,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  ring

private theorem ordinaryRay_diff (hV : Continuous V) (ell : ℕ) (τ : ℝ)
    {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    ordinaryRay V ell τ p =
      radialFormComplex 0 2 V ell τ (rayTest (by norm_num : (0:ℝ) < 2) p hp hc) -
      radialFormComplex 0 1 (fun _ => 0) ell 0 (rayTest zero_lt_one p hp hc) := by
  rw [radialForm_eq_rayEnergy (by norm_num : (0:ℝ) < 2) 0 hV,
    radialForm_eq_rayEnergy zero_lt_one 0 continuous_const]
  exact integral_sub (rayEnergy_integrable 0 2 hV ell τ hp hc).integrableOn
    (rayEnergy_integrable 0 1 continuous_const ell 0 hp hc).integrableOn

theorem ordinary_s (hV : Continuous V) (τ : ℝ) (p : Profile) :
    ordinary V τ (spatial p) = 4 * Real.pi * ordinaryRay V 0 τ p.val := by
  rw [ordinaryRay_diff hV 0 τ p.property.1 p.property.2.1, mul_sub,
    radial_identity_profile (by norm_num : (0:ℝ) < 2) 0 hV,
    radial_identity_profile zero_lt_one 0 continuous_const]
  rfl

theorem ordinary_p (hV : Continuous V) (τ : ℝ) (i : Fin 3) (p : Profile) :
    ordinary V τ (pSpatial i p) = pWeight * ordinaryRay V 1 τ (pRay p) := by
  rw [ordinaryRay_diff hV 1 τ (pRay_smooth p) (pRay_compact p),mul_sub]
  exact (congrArg₂ (· - ·) (p_radial_identity (by norm_num : (0:ℝ) < 2) 0 hV τ i p)
    (p_radial_identity zero_lt_one 0 (S := fun _ => 0) continuous_const 0 i p)).symm

theorem sp_ordinary (hV : Continuous V) (τ : ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ordinary V τ f = ordinary V τ (radialPart f) +
      (∑ i, ordinary V τ (pPart i hf hc)) + ordinary V τ (highPart hf hc) := by
  unfold ordinary
  rw [sp_shifted 0 2 hV τ hf hc,sp_shifted 0 1 continuous_const 0 hf hc,Finset.sum_sub_distrib]
  ring

theorem sp_zero_ball {b : ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : ∀ x : Space, ‖x‖ ≤ b → f x = 0) :
    (∀ r : ℝ, |r| ≤ b → sphereAvg f r = 0) ∧
    (∀ i r, |r| ≤ b → pRay (pProject i hf hc) r = 0) ∧
    (∀ x : Space, ‖x‖ ≤ b → highPart hf hc x = 0) := by
  have hs (r : ℝ) (hr : |r| ≤ b) : sphereAvg f r = 0 := by
    unfold sphereAvg sphereInt
    rw [setIntegral_eq_zero_of_forall_eq_zero,smul_zero]
    exact fun t ht => setIntegral_eq_zero_of_forall_eq_zero fun φ _ =>
      h _ (by simpa [norm_smul,unitVec_norm ht] using hr)
  have hp (i r) (hr : |r| ≤ b) : pRay (pProject i hf hc) r = 0 := by
    rw [pProject_ray,pAvg,moment,setIntegral_eq_zero_of_forall_eq_zero,smul_zero]
    intro z hz
    have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
    rw [h _ (by simpa [norm_smul,hw] using hr),smul_zero]
  refine ⟨hs,hp,fun x hx => ?_⟩
  have hr : |‖x‖| ≤ b := by simpa using hx
  have he (i) : pPart i hf hc x = 0 := by
    by_cases hx' : x = 0
    · simp [pPart,pSpatial,hx']
    have he' := hp i ‖x‖ hr
    unfold pRay at he'
    rw [pPart,pSpatial,(smul_eq_zero.mp he').resolve_left (norm_ne_zero_iff.mpr hx'),smul_zero]
  simp only [highPart,Pi.sub_apply,he,angPart,radialPart,hs _ hr,h _ hx,sub_zero]

def compensated (β : ℝ) (V : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ)
    (D : Space → Deriv3) (p : Triple) :=
  polarPull (fun x => energyDensity 0 β V τ x (f x) (D x)) p - excess β f D p

private theorem compensated_ray (h : Wave f D) (β : ℝ) (V : ℝ → ℝ) (τ : ℝ)
    {z : Angle} (hz : z ∈ angles) {r : ℝ} (hr : 0 < r) :
    compensated β V τ f D (r,z) = rayEnergy 0 β V 2 τ (fun s => f (s • omegaVec z)) r := by
  have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  have hn : ‖r • omegaVec z‖ = r := by simp [norm_smul,hw,abs_of_pos hr]
  dsimp only [compensated,polarPull]
  rw [smul_eq_mul,energyDensity_eq,hn,frame_energy _ hz.1 z.2]
  simp only [rayEnergy,rayKinetic,h.ray_deriv hw hr,map_smul,real_inner_smul_right,
    excess,evalSphere,evalDir,Nat.cast_ofNat]
  dsimp only [latVec,lngVec,omegaVec,Function.uncurry]
  ring

abbrev polarMeasure :=
  ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict angles))

private theorem compensated_eq (h : Wave f D) (β : ℝ) (hV : Continuous V) (τ : ℝ) :
    Integrable (compensated β V τ f D) polarMeasure ∧
    shifted 0 β V τ f = (∫ q, compensated β V τ f D q ∂polarMeasure) +
      ∫ q, excess β f D q ∂polarMeasure := by
  obtain ⟨hi,he⟩ := h.energy_integral 0 β hV τ
  refine ⟨(polar_data hi).1.sub' (excess_int β h),?_⟩
  unfold compensated
  rw [shifted,← he,(polar_data hi).2,
    integral_sub (polar_data hi).1 (excess_int β h),sub_add_cancel]

theorem ordinary_high_lower (hV : Continuous V) {τ b : ℝ}
    (h₂ : ∀ p : ℝ → ℂ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∀ r, |r| ≤ b → p r = 0) → 0 ≤ ordinaryRay V 2 τ p)
    (h : Wave f D) (hm : MeanZero f) (hz : ∀ i r, 0 < r → moment i f r = 0)
    (hf : ∀ x : Space, ‖x‖ ≤ b → f x = 0) : 0 ≤ ordinary V τ f := by
  obtain ⟨hi,he⟩ := compensated_eq h 2 hV τ
  obtain ⟨hj,he'⟩ := compensated_eq h 1 (V := fun _ => 0) continuous_const 0
  rw [ordinary,he,he',add_sub_add_comm,← integral_sub hi hj,
    ← integral_sub (excess_int 2 h) (excess_int 1 h)]
  apply add_nonneg
  · rw [integral_prod_symm _ (hi.sub' hj)]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem angle_compact.measurableSet] with z hz
    have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
    refine (h₂ _ (h.ray _ hw) (ray_compact h.compact hw) (fun r hr =>
      hf _ (by simpa [norm_smul,hw] using hr))).trans_eq ?_
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr =>
      (congrArg₂ (· - ·) (compensated_ray h 2 V τ hz hr)
        (compensated_ray h 1 (fun _ => 0) 0 hz hr)).symm
  rw [integral_prod _ ((excess_int 2 h).sub' (excess_int 1 h))]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 < 1 + r^2 := by positivity
  refine (div_nonneg (excess_nonneg zero_lt_one h hm hz hr) hp.le).trans_eq ?_
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [excess]
  field_simp
  ring

/-- Exterior angular estimate before imposing one-dimensional index bounds.
The potential can be extended continuously inside the excluded ball. -/
theorem exterior_sp_lower (hV : Continuous V) {τ b : ℝ}
    (h₂ : ∀ p : ℝ → ℂ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∀ r, |r| ≤ b → p r = 0) → 0 ≤ ordinaryRay V 2 τ p)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : ∀ x : Space, ‖x‖ ≤ b → f x = 0) :
    4 * Real.pi * ordinaryRay V 0 τ (sphereAvg f) +
      (∑ i, pWeight * ordinaryRay V 1 τ (pAvg i f)) ≤ ordinary V τ f := by
  obtain ⟨⟨_,hg⟩,hm,hz⟩ := highPart_data hf hc
  rw [sp_ordinary hV τ hf hc]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right
    (ordinary_high_lower hV h₂ hg hm (fun i r _ => hz i r) (sp_zero_ball hf hc h).2.2))
  refine congrArg₂ (· + ·) (ordinary_s hV τ (project hf hc)).symm
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [pPart,ordinary_p hV,pProject_ray]

theorem exteriorRay_eq (hV : Continuous V) (ell : ℕ) (τ : ℝ)
    {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    {b : ℝ} (hb : 0 ≤ b) (hz : ∀ r, |r| ≤ b → p r = 0) :
    ordinaryRay V ell τ p =
      ∫ r in Ioi b, ‖deriv (fun t : ℝ => t • p t) r‖^2 / 2 +
        (ell*((ell:ℝ)+1)/(2*r^2) + V r - τ) * ‖r • p r‖^2 := by
  rw [ordinaryRay_eq hV ell τ hp hc,← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ b by rw [ae_iff]; simp] with r hr
  rcases lt_or_gt_of_ne hr with h | h
  · rw [indicator_of_notMem (show r ∉ Ioi b from fun H => h.not_ge (le_of_lt H))]
    by_cases hr : 0 < r
    · have he : (fun t : ℝ => t • p t) =ᶠ[𝓝 r] (fun _ => (0:ℂ)) := by
        filter_upwards [Ioo_mem_nhds hr h] with t ht
        rw [hz t (by rw [abs_of_pos ht.1]; exact ht.2.le),smul_zero]
      rw [indicator_of_mem (show r ∈ Ioi 0 from hr)]
      simp only [he.deriv_eq]
      simp [hz r (by rw [abs_of_pos hr]; exact h.le)]
    exact indicator_of_notMem (show r ∉ Ioi 0 from hr) _
  rw [indicator_of_mem (show r ∈ Ioi 0 from lt_of_le_of_lt hb h),
    indicator_of_mem (show r ∈ Ioi b from h)]

end Angular

export Angular (ordinary ordinaryRay ordinary_eq ordinaryRay_eq sp_zero_ball sp_ordinary
  exterior_sp_lower exteriorRay_eq)
end
end AtomicIonization.Unconditional
