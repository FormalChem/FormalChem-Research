module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi5Exterior
public import FormalChemResearch.UniversalIonization.Spectral.RealLi5Riccati
public import FormalChemResearch.UniversalIonization.Spectral.RealAngularP1
public import FormalChemResearch.UniversalIonization.Spectral.Li5PureMain

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open MeasureTheory Filter OAI.CoulombAtom
open scoped Topology ContDiff InnerProductSpace ComplexConjugate

namespace AtomicIonization.Unconditional
open LithiumDianion Occupation MultiLevel

set_option maxHeartbeats 1200000

namespace Li5Removal
attribute [local irreducible] li5Screen


abbrev X := Configuration 5
abbrev G := Fin 3 → ℂ

def a (x : Space) := (5/2 + ‖x‖^2)/4
def b (x : Space) := a x / ‖x‖^2
def rad (x : Space) (g : G) : ℂ := ∑ j, x j • g j
def cost (x : Space) (g : G) :=
  (∑ j, a x * ‖g j‖^2) - b x * ‖rad x g‖^2

theorem radial_le (x : Space) (g : G) :
    b x * ‖rad x g‖^2 ≤ ∑ j, a x * ‖g j‖^2 := by
  rw [← Finset.mul_sum]
  by_cases hx : x = 0
  · simp [b,hx]
    unfold a
    positivity
  have h : ‖rad x g‖ ^ 2 ≤ ‖x‖^2 * ∑ j, ‖g j‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,EuclideanSpace.real_norm_sq_eq]
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => |x j|) (fun j => ‖g j‖)
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ b x by unfold b a; positivity)).trans_eq ?_
  unfold b
  field_simp

theorem cost_int {Y : Type} [MeasureSpace Y]
    {p : Y → Space} {g : Y → G} (hp : Measurable p) (hg : ∀ j, Measurable fun y => g y j)
    (hi : ∀ j, Integrable fun y => a (p y) * ‖g y j‖^2) :
    Integrable (fun y => b (p y) * ‖rad (p y) (g y)‖^2) ∧
      Integrable (fun y => cost (p y) (g y)) := by
  have ht := integrable_finsetSum Finset.univ (fun j _ => hi j)
  have hr : Integrable (fun y => b (p y) * ‖rad (p y) (g y)‖^2) := by
    apply ht.mono_nonneg
    · apply Measurable.aestronglyMeasurable
      unfold b a rad
      fun_prop
    · filter_upwards with y
      unfold b a
      positivity
    exact Eventually.of_forall fun y => radial_le _ _
  exact ⟨hr,ht.sub hr⟩

open Angular in
theorem frame_cost (D : Deriv3) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (φ : ℝ) :
    r^2 * cost (r • unitVec t φ) (fun j => D (spaceDirections j)) =
      (5/2 + r^2)/4 * (‖r • D (meridian t φ)‖^2 + ‖r • D (parallelVec φ)‖^2) := by
  have he (x : Space) : rad x (fun j => D (spaceDirections j)) = D x := by
    have hx : (∑ j, x j • spaceDirections j) = x := by
      ext j
      simp [spaceDirections,Pi.single_apply]
    simp only [rad,← map_smul,← map_sum,hx]
  have hn : ‖r • unitVec t φ‖ = r := by simp [norm_smul,unitVec_norm ht,abs_of_pos hr]
  rw [cost,← Finset.mul_sum,he,map_smul,Angular.frame_energy D ht φ,b,a,hn]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  ring

section One
open Angular Set
variable {f : Space → ℂ}

def grad (f : Space → ℂ) (x : Space) (j : Fin 3) := lineDeriv ℝ f x (spaceDirections j)
def reserve (f : Space → ℂ) := ∫ x, cost x (grad f x)

theorem grad_eq (hf : ContDiff ℝ ∞ f) (x : Space) (j : Fin 3) :
    grad f x j = fderiv ℝ f x (spaceDirections j) :=
  (hf.differentiable (by simp) x).lineDeriv_eq_fderiv

theorem reserve_int (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => cost x (grad f x)) := by
  have hg (j : Fin 3) : Continuous (fun x => grad f x j) := by
    simp_rw [grad_eq hf]
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  refine (cost_int (p := id) (g := grad f) measurable_id (fun j => (hg j).measurable) ?_).2
  intro j
  apply MultiLevel.weighted_integrable (hg j) _ (show Continuous a by unfold a; fun_prop)
  simp_rw [grad_eq hf]
  exact (hc.fderiv ℝ).comp_left (g := fun L : Deriv3 => L (spaceDirections j)) rfl

def halfRay (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ) (p : Triple) :=
  rayEnergy Z β S 0 τ (Angular.angularRay f p.2) p.1 +
    1/2 * (β+p.1^2) * ‖Angular.angularRay f p.2 p.1‖^2

private lemma halfRay_integrable (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (halfRay Z β S τ f) ((volume.restrict (Ioi 0)).prod (volume.restrict angles)) := by
  have hg : Continuous (halfRay Z β S τ f) := by
    have h := hf.continuous
    have hd := hf.continuous_fderiv (by simp)
    have ha := (sphereAvg_smooth hf).continuous
    have hb := (sphereAvg_smooth hf).continuous_deriv (by simp)
    have hw : Continuous omegaVec := unitVec_cont
    change Continuous (fun p => halfRay Z β S τ f p)
    simp only [halfRay,rayEnergy,rayKinetic,Angular.angularRay_deriv hf,Angular.angularRay]
    fun_prop
  obtain ⟨R,hR⟩ := Angular.angularRay_bound hc
  rw [Measure.prod_restrict]
  let K := Icc (-R) R ×ˢ angles
  have hK : IsCompact K := isCompact_Icc.prod Angular.angle_compact
  have hi : IntegrableOn (halfRay Z β S τ f) K (volume.prod volume) :=
    hg.continuousOn.integrableOn_compact hK
  refine hi.integrable_indicator hK.measurableSet |>.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod Angular.angle_compact.measurableSet)] with p hp
  by_cases h : p ∈ K
  · exact indicator_of_mem h _
  have hl : R < |p.1| := not_le.mp (fun hn => h ⟨abs_le.mp hn,hp.2⟩)
  have he : Angular.angularRay f p.2 =ᶠ[𝓝 p.1] fun _ => 0 :=
    ((continuous_abs.tendsto p.1).eventually (eventually_gt_nhds hl)).mono fun r hr =>
      hR p.2 hp.2 r hr
  simp [indicator_of_notMem h,halfRay,rayEnergy,rayKinetic,he.eq_of_nhds,he.deriv_eq]

private theorem remaining_density (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ} (hz : z ∈ angles)
    (hb : β = 5/2) :
    let D := fderiv ℝ f (r • omegaVec z)
    polarPull (fun x => Angular.angularDensity Z β S τ f x - cost x (grad f x)) (r,z) =
      halfRay Z β S τ f (r,z) +
      ((β+r^2)/4) * ((‖r • D (meridian z.1 z.2)‖^2 + ‖r • D (parallelVec z.2)‖^2) -
        2*‖Angular.angularRay f z r‖^2) := by
  subst β
  have h := Angular.angularDensity_pointwise Z (5/2) S τ hf hr hz
  dsimp only [polarPull,smul_eq_mul] at h ⊢
  rw [mul_sub,h,show grad f (r • omegaVec z) = _ from funext (grad_eq hf _),
    show r^2 * cost (r • omegaVec z) (fun j => fderiv ℝ f (r • omegaVec z) (spaceDirections j)) = _ from frame_cost (fderiv ℝ f (r • omegaVec z)) hr hz.1 z.2]
  simp only [Angular.channel,halfRay,rayEnergy,Nat.cast_zero,Nat.cast_one]
  ring

theorem remaining_lower (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    -(9921/1000) * (∫ x, ‖angPart f x‖^2) ≤ qBetaScreened 3 (5/2) li5Screen (angPart f) -
      reserve f := by
  let C := halfRay 3 (5/2) li5Screen (-(9921/1000)) f
  obtain ⟨hI,he⟩ := (ang_regular hf hc).energy_integral 3 (5/2) li5Screen_continuous (-(9921/1000))
  change Integrable (Angular.angularDensity 3 (5/2) li5Screen (-(9921/1000)) f) at hI
  have hA := reserve_int hf hc
  have hi := hI.sub hA
  simp only [Pi.sub_def] at hi
  rw [← sub_nonneg,sub_right_comm,← he]
  change 0 ≤ (∫ x, Angular.angularDensity 3 (5/2) li5Screen (-(9921/1000)) f x) - _
  rw [reserve,← integral_sub hI hA,(polar_data hi).2]
  have hi := (polar_data hi).1
  have hC := halfRay_integrable 3 (5/2) li5Screen_continuous (-(9921/1000)) hf hc
  refine le_trans (b := ∫ p, C p ∂((volume.restrict (Ioi 0)).prod (volume.restrict angles))) ?_ ?_
  · rw [integral_prod_symm _ hC]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem Angular.angle_compact.measurableSet] with z hz
    have hcc : HasCompactSupport (Angular.angularRay f z) := by
      obtain ⟨R,hR⟩ := Angular.angularRay_bound hc
      refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) R) ?_
      intro r hr
      exact hR z hz r (not_le.mp fun h => hr (by simpa using h))
    have hh := li5P0_half_angular_nonneg (Angular.angularRay_smooth hf z) hcc
    dsimp only [C,halfRay]
    exact hh
  rw [integral_prod _ hC,integral_prod _ hi]
  refine integral_mono_ae hC.integral_prod_left hi.integral_prod_left ?_
  filter_upwards [hC.prod_right_ae,ae_restrict_mem measurableSet_Ioi] with r hrC hr
  change 0 < r at hr
  let D := fun z => fderiv ℝ f (r • omegaVec z)
  let M := fun z : ℝ × ℝ => ‖r • D z (meridian z.1 z.2)‖^2
  let P := fun z : ℝ × ℝ => ‖r • D z (parallelVec z.2)‖^2
  let W := fun z => ‖Angular.angularRay f z r‖^2
  have hm := Angular.meridian_cont
  have hp := Angular.parallelVec_cont
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).comp (unitVec_cont.const_smul r)
  have iM : IntegrableOn M angles := (((hD.clm_apply hm).const_smul r).norm.pow 2).continuousOn.integrableOn_compact Angular.angle_compact
  have iP : IntegrableOn P angles := (((hD.clm_apply (hp.comp continuous_snd)).const_smul r).norm.pow 2).continuousOn.integrableOn_compact Angular.angle_compact
  have iW : IntegrableOn W angles := (((hf.continuous.comp (unitVec_cont.const_smul r)).sub
    continuous_const).norm.pow 2).continuousOn.integrableOn_compact Angular.angle_compact
  let V := fun z => (5/2+r^2)/4 * (M z + P z - 2 * W z)
  have iV : IntegrableOn V angles := ((iM.add iP).sub (iW.const_mul 2)).const_mul _
  have hn : 0 ≤ ∫ z in angles, V z := by
    have e := integral_sub (iM.add iP) (iW.const_mul 2)
    simp only [Pi.add_apply] at e
    unfold V
    rw [integral_const_mul,e,integral_add iM iP,integral_const_mul]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Angular.t_poincare hf r))
  have h := (le_add_of_nonneg_right (a := ∫ z in angles, C (r,z)) hn).trans_eq
    (integral_add hrC iV).symm
  exact h.trans_eq (setIntegral_congr_fun Angular.angle_compact.measurableSet fun z hz =>
    (remaining_density 3 (5/2) li5Screen (-(9921/1000)) hf hr hz rfl).symm)

theorem one_lower (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    shifted 3 (5/2) li5Screen (-(9921/1000)) (Angular.radialPart f) ≤
      shifted 3 (5/2) li5Screen (-(9921/1000)) f - reserve f := by
  rw [shifted,shifted,qBetaScreened_orthogonal 3 (5/2) li5Screen_continuous hf hc,
    mass_orthogonal hf hc]
  linarith only [remaining_lower hf hc]

end One

private theorem channel_bounds :
    SecondPeriod.ChannelBounds (screenedIndex 3 li5Screen) (5/2) (-9921/1000) 0
      [-271/20,-5053/500] := by
  have ht (v : RadialTestComplex) : li5RadialFormComplex 0 (-(173/20)) v ≤
      li5RadialFormComplex 0 (-(9921/1000)) v := by
    refine setIntegral_mono_on (li5RadialDensity_integrableOn 0 _ v)
      (li5RadialDensity_integrableOn 0 _ v) measurableSet_Ioi ?_
    intro r _
    unfold li5RadialPotential
    have he : -(9921/1000:ℝ) ≤ -(173/20) := by norm_num
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_sub (add_le_add le_rfl
        (div_le_div_of_nonneg_right (sub_le_sub_left he _) (by positivity))) le_rfl) (sq_nonneg _))
  have h2 : negIndexComplex (li5RadialFormComplex 0 (-(9921/1000))) ≤ 2 := by
    refine le_trans ?_ li5S2_negIndex_le
    refine iSup_le fun V => iSup_le fun hfd => iSup_le fun hV => ?_
    exact le_iSup_of_le V (le_iSup_of_le hfd (le_iSup_of_le
      (fun x hx => (ht x.val).trans_lt (hV x hx)) le_rfl))
  refine ⟨?_,?_,by norm_num, by norm_num⟩
  · intro p hp
    change p ∈ [(-271/20,0),(-5053/500,1)] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · norm_num [screenedIndex,← li5RadialFormComplex_zero]
      exact le_antisymm li5S0_negIndex_le bot_le
    · norm_num [screenedIndex,← li5RadialFormComplex_zero]
      exact li5S1_negIndex_le
  · norm_num [screenedIndex,← li5RadialFormComplex_zero]
    exact h2

section Occupation
variable {ι : Type} {n : ℕ} {u : FormVector (n+1)}

theorem finite_lower (h : SmoothState u) (i : Fin (n+1)) (σ : Fin 2)
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (t : Finset ι) :
    -(9921/1000) * (∑ m ∈ t, ∫ x, ‖sliceFn i u.value (e m) σ x‖^2) +
      (-(1907/500)) * (formMass u / ((n+1 : ℕ) : ℝ)) ≤
      ∑ m ∈ t, (qBetaScreened 3 (5/2) li5Screen (sliceFn i u.value (e m) σ) -
        reserve (sliceFn i u.value (e m) σ)) := by
  let f := fun m => sliceFn i u.value (e m) σ
  have H (m) := h.slice_regular i (e m) σ
  let μ := formMass u / ((n+1 : ℕ) : ℝ)
  have hμ : 0 ≤ μ := div_nonneg (formMass_nonneg u) (by positivity)
  have hβ : 0 < ((5/2 : ℚ) : ℝ) := by norm_num
  have h0 : deficit ((-9921/1000:ℚ):ℝ) [-271/20,-5053/500] * μ ≤
      ∑ m ∈ t, Angular.shifted 3 ((5/2:ℚ):ℝ) li5Screen ((-9921/1000:ℚ):ℝ)
        (Angular.radialPart (f m)) := by
    refine projected_occupation hβ li5Screen_continuous channel_bounds hμ
      (show 0 < 4*Real.pi by positivity) embed embed_injective spatial sRay profile_mass
      (fun τ q => Angular.radial_identity_profile hβ 3 li5Screen_continuous τ
        q.property.1 q.property.2.1) t (fun m => project (H m).1 (H m).2.1) ?_
    intro q hq
    refine le_trans (le_of_eq ?_) (spin_bound h.sobolev (fun s => (h.smooth s).continuous)
      i he t σ q hq)
    exact Finset.sum_congr rfl fun m _ => congrArg (fun z : ℂ => ‖z‖^2)
      (project_pair q (H m).1 (H m).2.1)
  norm_num [deficit] at h0
  have ht := h0.trans (Finset.sum_le_sum (s := t) fun m _ => one_lower (H m).1 (H m).2.1)
  simp only [Angular.shifted,Finset.sum_sub_distrib,← Finset.mul_sum,μ,f] at ht
  rw [Finset.sum_sub_distrib]
  linarith only [ht]

def gradAt (u : FormVector (n+1)) (s : Spins (n+1)) (i : Fin (n+1))
    (x : Configuration (n+1)) : G := fun j => u.gradient s i j x

def reserveAt (u : FormVector (n+1)) (i : Fin (n+1)) :=
  ∑ s, ∫ x, cost (x i) (gradAt u s i x)

theorem grad_int (h : SmoothState u) (i : Fin (n+1)) (s : Spins (n+1)) (j : Fin 3) :
    Integrable (fun x => a (x i) * ‖u.gradient s i j x‖^2) :=
  MultiLevel.weighted_integrable (h.grad_smooth i j s).continuous (h.grad_compact i j s)
    ((show Continuous a by unfold a; fun_prop).comp (continuous_apply i))

theorem reserveAt_int (h : SmoothState u) (i : Fin (n+1)) (s : Spins (n+1)) :
    Integrable (fun x => b (x i) * ‖rad (x i) (gradAt u s i x)‖^2) ∧
    Integrable (fun x => cost (x i) (gradAt u s i x)) :=
  cost_int (measurable_pi_apply i) (fun j => (h.grad_smooth i j s).continuous.measurable)
    (grad_int h i s)

def radAt (u : FormVector (n+1)) (i : Fin (n+1)) (s : Spins (n+1))
    (x : Configuration (n+1)) := rad (x i) (gradAt u s i x)

private theorem rad_slice (h : SmoothState u) (i : Fin (n+1)) (e : TailL2 n) (σ : Fin 2)
    (x : Space) :
    sliceFn i (radAt u i) e σ x = rad x (grad (sliceFn i u.value e σ) x) := by
  have hi (j : Fin 3) := (OAI.Coulomb.integrable_star_mul (Lp.memLp e)
    (MultiLevel.row_mem i (h.grad_smooth i j) (h.grad_compact i j) σ x)).const_mul (x j : ℂ)
  simp only [rad,grad,(h.slice_regular i e σ).2.2,Complex.real_smul,sliceFn,← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards with y
  have he : ((splitParticle i).symm ((σ,x),y) i).2 = x := by
    simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
  simp only [joint,radAt,rad,gradAt,he,Complex.real_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [Countable ι]

private theorem reserve_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, reserve (sliceFn i u.value (B m) σ)) (reserveAt u i) := by
  have hw : Continuous a := by unfold a; fun_prop
  have hg (j : Fin 3) := MultiLevel.weighted_parseval i B
    (fun s => (h.grad_smooth i j s).continuous) (h.grad_compact i j)
    hw.measurable (fun x => by unfold a; positivity) (fun s => grad_int h i s j)
  have hr := MultiLevel.weighted_parseval i B (g := radAt u i)
    (fun s => by
      have hd := fun j => (h.grad_smooth i j s).continuous
      unfold radAt rad gradAt
      fun_prop)
    (fun s => by
      have eq : radAt u i s = ∑ j : Fin 3,
          (fun x : Configuration (n+1) => x i j) • u.gradient s i j := by
        funext x
        rw [Finset.sum_apply]
        rfl
      rw [eq]
      exact HasCompactSupport.finset_sum fun j _ =>
        (h.grad_compact i j s).smul_left (f := fun x : Configuration (n+1) => x i j))
    (w := b) (by unfold b; fun_prop) (fun x => by unfold b a; positivity)
    (fun s => (reserveAt_int h i s).1)
  have hc := (hasSum_sum (s := Finset.univ) fun j _ => (hg j).2).sub hr.2
  have hv : reserveAt u i =
      (∑ j, ∑ s, ∫ x, a (x i) * ‖u.gradient s i j x‖^2) -
        ∑ s, ∫ x, b (x i) * ‖radAt u i s x‖^2 := by
    rw [Finset.sum_comm,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [radAt]
    rw [← integral_finsetSum _ (fun j _ => grad_int h i s j),
      ← integral_sub (integrable_finsetSum _ (fun j _ => grad_int h i s j))
        (reserveAt_int h i s).1]
    rfl
  rw [hv]
  refine hc.congr_fun fun m => ?_
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_finsetSum _ (fun j _ => (hg j).1 m σ),
    ← integral_sub (integrable_finsetSum _ (fun j _ => (hg j).1 m σ)) (hr.1 m σ)]
  simp only [rad_slice h,reserve,cost,grad,(h.slice_regular i (B m) σ).2.2]

private theorem particle_lower (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    -(9921/1000) * formMass u + 2 * (-(1907/500) * (formMass u / ((n+1 : ℕ) : ℝ))) ≤
      qBetaScreenedAt 3 (5/2) li5Screen u i - reserveAt u i := by
  have hm := MultiLevel.mass_series h i B
  have he := (MultiLevel.energy_series h i B 3 (show (0:ℝ) < 5/2 by norm_num)
    li5Screen_continuous).sub (reserve_series h i B)
  change Tendsto _ atTop (𝓝 (formMass u)) at hm
  refine le_of_tendsto_of_tendsto ((hm.const_mul (-(9921/1000):ℝ)).add_const _) he
    (Eventually.of_forall fun t => ?_)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
    finite_lower h i σ B.orthonormal t)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := t)] at H
  simpa only [Finset.sum_sub_distrib] using H

end Occupation

theorem smooth_occupation (u : FormVector 5) (h : SmoothState u) :
    -(57233/1000) * formMass u ≤
      (∑ i, qBetaScreenedAt 3 (5/2) li5Screen u i) - ∑ i, reserveAt u i := by
  obtain ⟨w,B,hB⟩ := exists_hilbertBasis ℂ (TailL2 4)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hsep : MeasureTheory.IsSeparable (sitesMeasure 4) := isSeparable_of_sigmaFinite (sitesMeasure 4)
  have hsc : SecondCountableTopology (TailL2 4) := Lp.SecondCountableTopology
  have : Countable w :=
    OAI.Coulomb.orthonormal_subtype_countable (hB ▸ B.orthonormal)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => particle_lower h i B)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_sub_distrib] at H
  refine le_trans (le_of_eq ?_) H
  norm_num
  ring

section Sphere
open HydrogenAngular

def flux (v : Space → ℂ) (w : Space) (s : Sphere) :=
  2 * (∑ j, w j * ⟪v s.val, T j v s.val⟫_ℝ) -
    2 * ⟪s.val,w⟫_ℝ * ‖v s.val‖^2

private theorem dot (x y : Space) : ⟪x,y⟫_ℝ = ∑ j, y j * x j := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

private theorem flux_zero {v : Space → ℂ} (hv : ContDiff ℝ ∞ v) (w : Space) :
    (∫ s, flux v w s ∂surface) = 0 := by
  let p (x : Space) := ⟪v x,v x⟫_ℂ
  have hp : ContDiff ℝ ∞ p := hv.inner ℂ hv
  let F (j : Fin 3) (s : Sphere) :=
    T j p s.val - 2 * (s.val j : ℂ) * p s.val
  have hi (j) : Integrable (F j) surface := by
    have ht := (T_smooth j hp).continuous
    have hc := hp.continuous
    apply sphere_int
    unfold F
    fun_prop
  have h (j : Fin 3) (s : Sphere) : (F j s).re =
      2 * ⟪v s.val,T j v s.val⟫_ℝ - 2 * s.val j * ‖v s.val‖^2 := by
    have hd (d : Space) : fderiv ℝ p s.val d =
        ⟪v s.val,fderiv ℝ v s.val d⟫_ℂ + ⟪fderiv ℝ v s.val d,v s.val⟫_ℂ :=
      fderiv_inner_apply ℂ (hv.differentiable (by simp) _) (hv.differentiable (by simp) _) d
    have hr (x y : ℂ) : (⟪x,y⟫_ℂ).re = ⟪x,y⟫_ℝ := (real_inner_eq_re_inner ℂ x y).symm
    have ht (x : ℂ) : (2 * x).re = 2 * x.re := by rw [two_mul,Complex.add_re,two_mul]
    simp only [F,T,d,R,hd,Complex.sub_re,mul_assoc,ht,Complex.re_ofReal_mul,Complex.add_re,p,hr,
      real_inner_self_eq_norm_sq]
    rw [← Complex.real_smul,inner_sub_right,real_inner_smul_right,
      real_inner_comm _ (v s.val),real_inner_comm (fderiv ℝ v s.val s.val) (v s.val)]
    ring
  have he (s : Sphere) : flux v w s = ∑ j, w j * (F j s).re := by
    simp only [flux,h,dot,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  have hre (j) : Integrable (fun s => (F j s).re) surface := (hi j).re
  rw [integral_finsetSum _ (fun j _ => (hre j).const_mul (w j))]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz : (∫ s, F j s ∂surface) = 0 := HydrogenAngular.sphere_div j hp
  rw [integral_const_mul]
  have he : (∫ s, (F j s).re ∂surface) = (∫ s, F j s ∂surface).re := integral_re (hi j)
  rw [he,hz,Complex.zero_re,mul_zero]

def localBarta (w x : Space) := -2 * ⟪x,w⟫_ℝ - ‖w - ⟪x,w⟫_ℝ • x‖^2

/-- The logarithmic angular derivative of the exponential trial in the
current coordinate is the negative tangential projection of the fixed
force w. The square below uses that derivative directly. -/
private theorem square (v : Space → ℂ) (w : Space) (s : Sphere) :
    localBarta w s.val * ‖v s.val‖^2 ≤ ∑ j, ‖T j v s.val‖^2 + flux v w s := by
  let y := w - ⟪s.val,w⟫_ℝ • s.val
  have h0 : ∑ j, s.val j * ⟪v s.val,T j v s.val⟫_ℝ = 0 := by
    have ht : ∑ j, s.val j • T j v s.val = 0 := by
      simp only [Complex.real_smul,HydrogenAngular.tangent_cancel]
    simp_rw [← real_inner_smul_right]
    rw [← inner_sum,ht,inner_zero_right]
  have hy : ∑ j, y j * ⟪v s.val,T j v s.val⟫_ℝ =
      ∑ j, w j * ⟪v s.val,T j v s.val⟫_ℝ := by
    simp only [y,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,sub_mul,mul_assoc,
      Finset.sum_sub_distrib,← Finset.mul_sum,h0,mul_zero,sub_zero]
  have H := Finset.sum_nonneg (s := Finset.univ) fun j _ =>
    sq_nonneg ‖y j • v s.val + T j v s.val‖
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hy,
    ← EuclideanSpace.real_norm_sq_eq] at H
  change (-2 * ⟪s.val,w⟫_ℝ - ‖y‖^2) * _ ≤ _
  unfold flux
  linarith only [H]

theorem sphere_barta {v : Space → ℂ} (hv : ContDiff ℝ ∞ v) (w : Space) :
    (∫ s : Sphere, localBarta w s.val * ‖v s.val‖^2 ∂surface) ≤ angularEnergy v := by
  have hc := hv.continuous
  have ht (j) := (T_smooth j hv).continuous
  have hi : Integrable (fun s : Sphere => ∑ j, ‖T j v s.val‖^2) surface :=
    sphere_int (by fun_prop)
  have hj : Integrable (flux v w) surface := by
    apply sphere_int
    unfold flux
    fun_prop
  refine le_trans (integral_mono (sphere_int (by unfold localBarta; fun_prop))
    (hi.add hj) (fun s => square v w s)) ?_
  simp only [Pi.add_apply,integral_add hi hj,flux_zero hv,add_zero]
  exact le_rfl

end Sphere

section Polar
open HydrogenAngular
abbrev R := Set.Ioi (0:ℝ)
abbrev Radii := Fin 5 → R
abbrev Angles := Fin 5 → Sphere
abbrev angularMeasure : Measure Angles := Measure.pi fun _ => surface
abbrev radialMeasure : Measure Radii := Measure.pi fun _ => Measure.volumeIoiPow 2

def point (r : Radii) (n : Angles) : X := fun i => (r i).val • (n i).val

theorem point_norm (r : Radii) (n : Angles) (i : Fin 5) :
    ‖point r n i‖ = (r i).val := by
  simp only [point,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos (show 0 < (r i).val from (r i).property)]

theorem point_mp : MeasurePreserving (fun z : Angles × Radii => point z.2 z.1)
    (angularMeasure.prod radialMeasure) volume := by
  let e := (homeomorphUnitSphereProd Space).toMeasurableEquiv
  have hm : MeasurePreserving e (volume.comap Subtype.val) (surface.prod (Measure.volumeIoiPow 2)) := by
    simpa only [show Module.finrank ℝ Space - 1 = 2 by simp [Space]] using!
      (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have hv : MeasurePreserving (Subtype.val : ({0}ᶜ : Set Space) → Space)
      (volume.comap Subtype.val) volume := by
    exact ⟨measurable_subtype_coe,by
      rw [map_comap_subtype_coe (measurableSet_singleton _).compl,restrict_compl_singleton]⟩
  have ht : MeasurePreserving (fun z : Sphere × R => z.2.val • z.1.val)
      (surface.prod (Measure.volumeIoiPow 2)) volume := by
    have he : (fun z : Sphere × R => z.2.val • z.1.val) = Subtype.val ∘ e.symm :=
      funext fun z => (homeomorphUnitSphereProd_symm_apply_coe Space z).symm
    rw [he]
    exact hv.comp hm.symm
  exact (measurePreserving_pi (fun _ : Fin 5 => surface.prod (Measure.volumeIoiPow 2))
    (fun _ => volume) (fun _ => ht)).comp
      (measurePreserving_arrowProdEquivProdArrow Sphere R (Fin 5)
        (fun _ => surface) (fun _ => Measure.volumeIoiPow 2)).symm

def spaceFn (u : FormVector 5) (s : Spins 5) (i : Fin 5) (y : Configuration 4)
    (x : Space) := u.value s (insertSpace i (x,y))

variable {u : FormVector 5}

theorem spaceFn_smooth (h : SmoothState u) (s : Spins 5) (i : Fin 5) (y : Configuration 4) :
    ContDiff ℝ ∞ (spaceFn u s i y) :=
  (h.smooth s).comp ((insertSpace i).contDiff.comp (contDiff_id.prodMk contDiff_const))

theorem spaceFn_grad (h : SmoothState u) (s : Spins 5) (i : Fin 5) (y : Configuration 4)
    (x : Space) (j : Fin 3) :
    d j (spaceFn u s i y) x = gradAt u s i (insertSpace i (x,y)) j := by
  have hd : HasFDerivAt (fun z : Space => (z,y))
      (ContinuousLinearMap.inl ℝ Space (Configuration 4)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have he := ((h.smooth s).differentiable (by simp) (insertSpace i (x,y))).hasFDerivAt.comp x
    ((insertSpace i).hasFDerivAt.comp x hd)
  unfold d spaceFn
  rw [show fderiv ℝ (fun z => u.value s (insertSpace i (z,y))) x = _ from he.fderiv]
  change fderiv ℝ (u.value s) (insertSpace i (x,y)) (insertSpace i (spaceDirections j,0)) = _
  rw [insertSpace_dir,h.deriv]
  rfl

theorem cost_stretch {v : Space → ℂ} (hv : ContDiff ℝ ∞ v) (r : R) (s : Sphere) :
    cost (r.val • s.val) (fun j => d j v (r.val • s.val)) =
      ((r.val^2 + 5/2)/(4*r.val^2)) * ∑ j, ‖T j (stretch v r.val) s.val‖^2 := by
  have hr : 0 < r.val := r.property
  have hn : ‖r.val • s.val‖ = r.val := by simp [norm_smul,abs_of_pos hr]
  have he : rad (r.val • s.val) (fun j => d j v (r.val • s.val)) =
      r.val • velocity v r.val s := by
    have he : ∑ j, s.val j • spaceDirections j = s.val := by
      ext j
      simp [spaceDirections,Pi.single_apply]
    simp only [rad,d,PiLp.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,
      ← map_smul,← map_sum,he,velocity]
  rw [HydrogenAngular.tangent_stretch hv,cost,← Finset.mul_sum,he,b,a,hn,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,kinetic]
  field_simp
  ring

def kineticRow (u : FormVector 5) (s : Spins 5) (i : Fin 5) (x : X) :=
  cost (x i) (gradAt u s i x)

def insertAngle (i : Fin 5) (l : Fin 4 → Sphere) (t : Sphere) : Angles :=
  i.insertNth (α := fun _ => Sphere) t l

private theorem insert_point (r : Radii) (i : Fin 5) (l : Fin 4 → Sphere) (t : Sphere) :
    point r (insertAngle i l t) = insertSpace i ((r i).val • t.val,
      fun k => (r (i.succAbove k)).val • (l k).val) := by
  funext j
  change _ = i.insertNth (α := fun _ => Space) ((r i).val • t.val)
    (fun k => (r (i.succAbove k)).val • (l k).val) j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [point,insertAngle]

theorem row_lower (h : SmoothState u) (s : Spins 5) (r : Radii) (i : Fin 5)
    (l : Fin 4 → Sphere) (w : Space) {c : ℝ} (hc : 0 ≤ c)
    (hc' : 4*c*(r i).val^2 ≤ (r i).val^2 + 5/2) :
    (∫ t : Sphere, c * localBarta w t.val *
        ‖u.value s (point r (insertAngle i l t))‖^2 ∂surface) ≤
      ∫ t : Sphere, kineticRow u s i (point r (insertAngle i l t)) ∂surface := by
  let y : Configuration 4 := fun k => (r (i.succAbove k)).val • (l k).val
  let v := spaceFn u s i y
  have hv := spaceFn_smooth h s i y
  have hp : 0 < (r i).val := (r i).property
  have he (t : Sphere) : kineticRow u s i (point r (insertAngle i l t)) =
      ((r i).val^2 + 5/2)/(4*(r i).val^2) * ∑ j, ‖T j (stretch v (r i).val) t.val‖^2 := by
    rw [← cost_stretch hv (r i) t,kineticRow,insert_point]
    have hx : insertSpace i ((r i).val • t.val,y) i = (r i).val • t.val :=
      Fin.insertNth_apply_same (α := fun _ => Space) i _ y
    simp only [spaceFn_grad h]
    exact congrArg (fun z => cost z (gradAt u s i (insertSpace i ((r i).val • t.val,y)))) hx
  simp_rw [he,insert_point,mul_assoc c]
  rw [integral_const_mul,integral_const_mul]
  have hb := sphere_barta (stretch_smooth hv (r i).val) w
  refine (mul_le_mul_of_nonneg_left hb hc).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [le_div_iff₀ (by positivity)]
    linarith
  exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

abbrev Perm := Equiv.Perm (Fin 5)

def dirs (π : Perm) (n : Angles) : Fin 5 → Space := fun j => (n (π j)).val

def row (f : BartaField) (π : Perm) (i : Fin 5) (n : Angles) :=
  (f.c i : ℝ) * localBarta (angularForce f (dirs π n) i) (dirs π n i)

theorem row_int (h : SmoothState u) (s : Spins 5) (r : Radii) (π : Perm)
    (f : BartaField) (i : Fin 5) :
    Integrable (fun n => row f π i n * ‖u.value s (point r n)‖^2) angularMeasure := by
  have hc : Continuous (fun n => row f π i n * ‖u.value s (point r n)‖^2) := by
    have hu := (h.smooth s).continuous
    unfold row localBarta angularForce dirs point
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem force_fixed (f : BartaField) (π : Perm) (i : Fin 5) (l : Fin 4 → Sphere)
    (t t' : Sphere) : angularForce f (dirs π (insertAngle (π i) l t)) i =
      angularForce f (dirs π (insertAngle (π i) l t')) i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : i = j
  · simp [hj,BartaField.K]
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (π.injective.ne (Ne.symm hj))
  simp only [dirs,insertAngle,← hk,Fin.insertNth_apply_succAbove]

theorem row_integral (h : SmoothState u) (s : Spins 5) (r : Radii) (π : Perm)
    (f : BartaField) (ha : f.Admissible (fun j => (r (π j)).val)) (i : Fin 5)
    (hi : Integrable (fun n => kineticRow u s (π i) (point r n)) angularMeasure) :
    (∫ n, row f π i n * ‖u.value s (point r n)‖^2 ∂angularMeasure) ≤
      ∫ n, kineticRow u s (π i) (point r n) ∂angularMeasure := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => Sphere) (π i)).symm
  have he : MeasurePreserving e (surface.prod (Measure.pi fun _ : Fin 4 => surface))
      angularMeasure := (measurePreserving_piFinSuccAbove (fun _ => surface) (π i)).symm
  have hl := he.integrable_comp_of_integrable (row_int h s r π f i)
  have hr := he.integrable_comp_of_integrable hi
  simp only [Function.comp_def] at hl hr
  rw [← he.integral_comp' (fun n => row f π i n * ‖u.value s (point r n)‖^2),
    ← he.integral_comp' (fun n => kineticRow u s (π i) (point r n)),
    integral_prod_symm _ hl,integral_prod_symm _ hr]
  refine integral_mono_ae hl.integral_prod_right hr.integral_prod_right ?_
  filter_upwards with l
  let t₀ := l 0
  let w := angularForce f (dirs π (insertAngle (π i) l t₀)) i
  refine le_trans (le_of_eq ?_) (row_lower h s r (π i) l w (ha i).1 (ha i).2)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change row f π i (insertAngle (π i) l t) * _ = _
  rw [row,force_fixed f π i l t t₀]
  have hd : dirs π (insertAngle (π i) l t) i = t.val := by simp [dirs,insertAngle]
  rw [hd]
  rfl

end Polar

def m₀ (x : X) := li5Moment (23/20) (22189/6250) (2407/10000) (minRadius x)
def m₁ (x : X) := li5Moment 2 (126409/200000) (5161/10000) (secondMinRadius x)
def V (x : X) := screenedPotential 3 (5/2) li5Screen x + m₀ x + m₁ x

theorem screened_perm (x : X) (π : Perm) :
    screenedPotential 3 (5/2) li5Screen (x ∘ π) = screenedPotential 3 (5/2) li5Screen x := by
  unfold screenedPotential removalPotential
  simp only [Function.comp_apply]
  have he (i : Fin 5) := Equiv.sum_comp π
    (fun j => (5/2 + ‖x i‖^2 + ‖x j‖^2) / ‖x i - x j‖)
  simp_rw [he]
  rw [Equiv.sum_comp π (fun i => ∑ j, (5/2 + ‖x i‖^2 + ‖x j‖^2) / ‖x i - x j‖),
    Equiv.sum_comp π (fun i => ‖x i‖),Equiv.sum_comp π (fun i => li5Screen ‖x i‖)]

theorem screened_pairs (x : X) :
    screenedPotential 3 (5/2) li5Screen x =
      (li5Pairs.map fun (i,j) => li5Pair x i j).sum +
        ∑ i, (-3 * li5Radius x i - li5Screen (li5Radius x i)) := by
  have he (i j : Fin 5) : li5Pair x i j = li5Pair x j i := by
    rw [li5Pair,li5Pair,norm_sub_rev]
    ring
  have hz (i : Fin 5) : li5Pair x i i = 0 := by simp [li5Pair]
  change 1/2 * (∑ i, ∑ j, li5Pair x i j) - 3 * (∑ i, li5Radius x i) -
    ∑ i, li5Screen (li5Radius x i) = _
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [li5Pairs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.sum_univ_five,hz]
  simp only [he 1 0,he 2 0,he 2 1,he 3 0,he 3 1,he 3 2,he 4 0,he 4 1,he 4 2,he 4 3]
  ring

theorem sorted_V (x : X) :
    V x = li5ZeroBarta (x ∘ Tuple.sort (li5Radius x)) := by
  let π := Tuple.sort (li5Radius x)
  have hm : minRadius x = ‖x (π 0)‖ := by
    obtain ⟨i,hi⟩ := minRadius_attained x
    obtain ⟨j,rfl⟩ := π.surjective i
    exact le_antisymm (minRadius_le x _) (hi.symm ▸
      (show ‖x (π 0)‖ ≤ ‖x (π j)‖ from Tuple.monotone_sort (li5Radius x) (Fin.zero_le j)))
  rw [V,← screened_perm x π,screened_pairs,m₀,m₁,hm]
  unfold li5ZeroBarta
  change _ + _ + _ = (li5Pairs.map fun (i,j) => li5Pair (x ∘ π) i j).sum +
    li5Moment (23/20) (22189/6250) (2407/10000) ‖x (π 0)‖ +
    li5Moment 2 (126409/200000) (5161/10000) (secondMinRadius x) +
    ∑ i, (-3 * li5Radius (x ∘ π) i - li5Screen (li5Radius (x ∘ π) i))
  ring

section Fibre
open HydrogenAngular
variable {u : FormVector 5}

def sector (π : Perm) : Set X := {x | StrictMono (li5Radius x ∘ π)}

theorem sector_measurable (π : Perm) : MeasurableSet (sector π) := by
  have he : sector π = ⋂ i, ⋂ j, ⋂ (_ : i < j),
      {x : X | ‖x (π i)‖ < ‖x (π j)‖} := by
    ext x
    simp [sector,StrictMono,li5Radius]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply (π i)).norm
      (measurable_pi_apply (π j)).norm

theorem unique_order {ρ : Fin 5 → ℝ} {π : Perm} (h : StrictMono (ρ ∘ π)) :
    π = Tuple.sort ρ :=
  Tuple.eq_sort_iff.mpr ⟨h.monotone, fun _ _ _ he => (congrArg π (h.injective he)).le⟩

/-- Except on equal-radius sets, exactly one of the 5! indicators is one. -/
theorem partition_integral {g : X → ℝ} (hg : Integrable g) :
    (∫ x, g x) = ∑ π : Perm, ∫ x, (sector π).indicator g x := by
  classical
  rw [← integral_finsetSum _ (fun π _ => hg.indicator (sector_measurable π))]
  refine integral_congr_ae ?_
  have hd : ∀ᵐ x : X, ∀ i j : Fin 5, i ≠ j → ‖x i‖ ≠ ‖x j‖ :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (ae_pair_radius_ne i j)
  filter_upwards [hd] with x hx
  let π := Tuple.sort (li5Radius x)
  have hs : x ∈ sector π := fun i j hij => (Tuple.monotone_sort (li5Radius x) hij.le).lt_of_ne
    (hx _ _ (π.injective.ne hij.ne))
  rw [Finset.sum_eq_single_of_mem π (Finset.mem_univ _), Set.indicator_of_mem hs]
  exact fun σ _ hn => Set.indicator_of_notMem (fun he => hn (unique_order (π := σ) (ρ := li5Radius x) he)) g

def deficitAt (u : FormVector 5) (s : Spins 5) (x : X) :=
  77/2 * ‖u.value s x‖^2 - V x * ‖u.value s x‖^2

end Fibre
end Li5Removal
end AtomicIonization.Unconditional
end
