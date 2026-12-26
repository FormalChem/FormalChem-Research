module

public import FormalChemResearch.UniversalIonization.Spectral.RealFluorineExterior.Part01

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
open MultiLevel (deficit offset)
variable {θ : ℝ} {ell : ℕ} {levels : List ℚ}
open Occupation MultiLevel
open OAI.Coulomb (inner_toLp_complex integrable_star_mul)
variable {ι : Type} {n N : ℕ} {u : FormVector (n+1)}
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

def fraction (r : ℝ) := (14/25)/(r + 14/25)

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
    AtomicIonization.Unconditional.ExteriorLower 9 (7/50) (-111239/1400) 13 := by
  intro G hs
  have he : ‖fermionGraphValue 13 G‖ ^ 2 = formMass (graphFormVector G) := by
    rw [graphValue_norm_sq, formMass]
    exact Finset.sum_congr rfl (fun s _ => lp_norm_sq (graphComponent s none G))
  rw [he]
  exact Fluorine.form_lower (graphFormVector_sobolev G) hs

end
end AtomicIonization.Unconditional
