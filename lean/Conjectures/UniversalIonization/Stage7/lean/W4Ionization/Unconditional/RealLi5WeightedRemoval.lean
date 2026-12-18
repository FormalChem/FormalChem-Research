import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLiAnionTrial
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi5Exterior
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi5Riccati
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealAngularP1
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5PureMain

noncomputable section
open MeasureTheory Filter OAI.CoulombAtom
open scoped Topology ContDiff InnerProductSpace ComplexConjugate

namespace W4Ionization.Unconditional
open LithiumDianion Occupation MultiLevel

set_option maxHeartbeats 1200000

namespace Li5Removal
attribute [local irreducible] li5Screen

open private Angular.meridian_cont Angular.parallelVec_cont Angular.frame_energy
  Angular.angularRay Angular.angularRay_smooth Angular.angularRay_bound Angular.angularRay_deriv Angular.t_poincare
  Angular.angle_compact Angular.angularDensity Angular.angularDensity_pointwise Angular.channel
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealAngularS0
open private MultiLevel.weighted_parseval MultiLevel.row_mem MultiLevel.mass_series
  MultiLevel.energy_series MultiLevel.weighted_integrable
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealAngularP1
open private HydrogenAngular.sphere_div HydrogenAngular.tangent_stretch
  HydrogenAngular.tangent_cancel from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHydrogenAngular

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

private def halfRay (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ) (p : Triple) :=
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

private def radAt (u : FormVector (n+1)) (i : Fin (n+1)) (s : Spins (n+1))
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

private def flux (v : Space → ℂ) (w : Space) (s : Sphere) :=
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

private def localBarta (w x : Space) := -2 * ⟪x,w⟫_ℝ - ‖w - ⟪x,w⟫_ℝ • x‖^2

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

private theorem row_int (h : SmoothState u) (s : Spins 5) (r : Radii) (π : Perm)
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

private def sector (π : Perm) : Set X := {x | StrictMono (li5Radius x ∘ π)}

private theorem sector_measurable (π : Perm) : MeasurableSet (sector π) := by
  have he : sector π = ⋂ i, ⋂ j, ⋂ (_ : i < j),
      {x : X | ‖x (π i)‖ < ‖x (π j)‖} := by
    ext x
    simp [sector,StrictMono,li5Radius]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply (π i)).norm
      (measurable_pi_apply (π j)).norm

private theorem unique_order {ρ : Fin 5 → ℝ} {π : Perm} (h : StrictMono (ρ ∘ π)) :
    π = Tuple.sort ρ :=
  Tuple.eq_sort_iff.mpr ⟨h.monotone, fun _ _ _ he => (congrArg π (h.injective he)).le⟩

/-- Except on equal-radius sets, exactly one of the 5! indicators is one. -/
private theorem partition_integral {g : X → ℝ} (hg : Integrable g) :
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

private def deficitAt (u : FormVector 5) (s : Spins 5) (x : X) :=
  77/2 * ‖u.value s x‖^2 - V x * ‖u.value s x‖^2

/-- The sorting permutation is constant over a whole angular fibre. Reindex
only the finite sum of angular energies, leaving the wave function in its
original variables. This handles every strict ordering with multiplicity one. -/
private theorem fibre_lower (h : SmoothState u) (s : Spins 5) (r : Radii)
    (π : Perm) (hπ : StrictMono ((fun i => (r i).val) ∘ π))
    (hg : Integrable (fun n => deficitAt u s (point r n)) angularMeasure)
    (hk : ∀ i, Integrable (fun n => kineticRow u s i (point r n)) angularMeasure) :
    (∫ n, deficitAt u s (point r n) ∂angularMeasure) ≤
      ∫ n, ∑ i, kineticRow u s i (point r n) ∂angularMeasure := by
  let ρ := fun i => (r i).val
  obtain ⟨f,ha,hf⟩ := li5_geometry_pure_kernel (ρ ∘ π) hπ.monotone
    (fun j => (show 0 < (r (π j)).val from (r (π j)).property).le)
  let T := fun i n => row f π i n * ‖u.value s (point r n)‖^2
  have hi (i) : Integrable (T i) angularMeasure := row_int h s r π f i
  refine le_trans (integral_mono_ae hg (integrable_finsetSum Finset.univ (fun i _ => hi i)) ?_) ?_
  · filter_upwards with n
    let x := point r n
    have hx : li5Radius x = ρ := funext (point_norm r n)
    have hi : Function.Injective (x ∘ π) := by
      intro i j he
      apply hπ.injective
      change ρ (π i) = ρ (π j)
      rw [← hx]
      exact congrArg norm he
    have h0 := hf (x ∘ π) (dirs π n) (funext fun j => point_norm r n (π j)) hi
      (fun j => unit _) (fun j => rfl)
    have he : V x = li5ZeroBarta (x ∘ π) := by
      have heq : π = Tuple.sort ρ := unique_order hπ
      rw [sorted_V,hx,heq]
    change 77/2 * ‖u.value s x‖^2 - V x * ‖u.value s x‖^2 ≤
      ∑ i, row f π i n * ‖u.value s x‖^2
    rw [← sub_mul,← Finset.sum_mul,he]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr h0) (sq_nonneg _)
  rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => hk i),
    ← Equiv.sum_comp π (fun i => ∫ n, kineticRow u s i (point r n) ∂angularMeasure)]
  exact Finset.sum_le_sum fun i _ => row_integral h s r π f ha i (hk _)

private theorem mp : MeasurePreserving (fun z : Radii × Angles => point z.1 z.2)
    (radialMeasure.prod angularMeasure) volume :=
  point_mp.comp Measure.measurePreserving_swap

private theorem to_polar {g : X → ℝ} (hi : Integrable g) :
    (∫ x, g x) = ∫ r, ∫ n, g (point r n) ∂angularMeasure ∂radialMeasure := by
  have he := integral_map mp.measurable.aemeasurable
    (show AEStronglyMeasurable g (Measure.map (fun z : Radii × Angles => point z.1 z.2)
      (radialMeasure.prod angularMeasure)) by rw [mp.map_eq]; exact hi.aestronglyMeasurable)
  rw [mp.map_eq] at he
  exact he.trans (integral_prod _ (mp.integrable_comp_of_integrable hi))

private theorem compare_sectors {g k : X → ℝ} (hg : Integrable g) (hk : Integrable k)
    (h : ∀ π : Perm, ∀ᵐ r ∂radialMeasure, StrictMono ((fun i => (r i).val) ∘ π) →
      (∫ n, g (point r n) ∂angularMeasure) ≤ ∫ n, k (point r n) ∂angularMeasure) :
    (∫ x, g x) ≤ ∫ x, k x := by
  rw [partition_integral hg,partition_integral hk]
  refine Finset.sum_le_sum fun π _ => ?_
  have h₁ := hg.indicator (sector_measurable π)
  have h₂ := hk.indicator (sector_measurable π)
  rw [to_polar h₁,to_polar h₂]
  refine integral_mono_ae (mp.integrable_comp_of_integrable h₁).integral_prod_left
    (mp.integrable_comp_of_integrable h₂).integral_prod_left ?_
  filter_upwards [h π] with r hr
  have he (n : Angles) : point r n ∈ sector π ↔ StrictMono ((fun i => (r i).val) ∘ π) := by
    change StrictMono (li5Radius (point r n) ∘ π) ↔ _
    rw [show li5Radius (point r n) = _ from funext (point_norm r n)]
  by_cases hs : StrictMono ((fun i => (r i).val) ∘ π)
  · simp only [Set.indicator,he,hs,ite_true]
    exact hr hs
  simp only [Set.indicator,he,hs,ite_false,le_refl]

theorem component_lower (h : SmoothState u) (s : Spins 5)
    (hi : Integrable (fun x => V x * ‖u.value s x‖^2)) :
    77/2 * (∫ x, ‖u.value s x‖^2) - (∫ x, V x * ‖u.value s x‖^2) ≤
      ∑ i, ∫ x, kineticRow u s i x := by
  have hm := (h.sobolev.1 s).norm.integrable_sq
  have hg : Integrable (deficitAt u s) := (hm.const_mul _).sub hi
  have hk (i) : Integrable (kineticRow u s i) := (reserveAt_int h i s).2
  have ht := integrable_finsetSum Finset.univ (fun i _ => hk i)
  rw [← integral_const_mul,← integral_sub (hm.const_mul _) hi,← integral_finsetSum _ (fun i _ => hk i)]
  change (∫ x, deficitAt u s x) ≤ _
  refine compare_sectors hg ht fun π => ?_
  filter_upwards [(mp.integrable_comp_of_integrable hg).prod_right_ae,
    ae_all_iff.mpr (fun i => (mp.integrable_comp_of_integrable (hk i)).prod_right_ae)]
    with r hg' hk' hr
  exact fibre_lower h s r π hr hg' hk'

end Fibre

section Limits

/-- Convergence of nonnegative densities in integral and almost everywhere
allows a bounded measurable factor, including either discontinuous moment. -/
private theorem bounded_factor {p : ℕ → X → ℝ} {q w : X → ℝ} {C : ℝ}
    (hp : ∀ m, Integrable (p m)) (hq : Integrable q)
    (hp0 : ∀ m x, 0 ≤ p m x) (hq0 : ∀ x, 0 ≤ q x)
    (ht : Tendsto (fun m => ∫ x, p m x) atTop (𝓝 (∫ x, q x)))
    (ha : ∀ᵐ x, Tendsto (fun m => p m x) atTop (𝓝 (q x)))
    (hw : Measurable w)
    (hs : ∀ m, ∀ᵐ x, C < ‖w x‖ → p m x = 0 ∧ q x = 0) :
    (∀ m, Integrable fun x => w x * p m x) ∧ Integrable (fun x => w x * q x) ∧
    Tendsto (fun m => ∫ x, w x * p m x) atTop (𝓝 (∫ x, w x * q x)) := by
  have hi {v : X → ℝ} (hv : Integrable v)
      (h : ∀ᵐ x, C < ‖w x‖ → v x = 0) : Integrable fun x => w x * v x := by
    apply (hv.norm.const_mul C).mono' (hw.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    filter_upwards [h] with x hx
    rcases le_or_gt ‖w x‖ C with hle | hlt
    · rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    simp [hx hlt]
  have h1 (m) := hi (hp m) ((hs m).mono fun _ hx he => (hx he).1)
  have h2 := hi hq ((hs 0).mono fun _ hx he => (hx he).2)
  refine ⟨h1,h2,?_⟩
  let g := fun m x => min (p m x) (q x)
  have hg (m) : Integrable (g m) := (hp m).inf hq
  have hlim : Tendsto (fun m => ∫ x, g m x) atTop (𝓝 (∫ x, q x)) := by
    refine tendsto_integral_of_dominated_convergence q
      (fun m => (hg m).aestronglyMeasurable) hq (fun m => Eventually.of_forall fun x => ?_) ?_
    · unfold g
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp0 m x) (hq0 x))]
      exact min_le_right _ _
    filter_upwards [ha] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := q x))
  have hdiff : Tendsto (fun m => C * ((∫ x, p m x) + (∫ x, q x) - 2*(∫ x, g m x)))
      atTop (𝓝 0) := by
    simpa only [show ∀ a : ℝ, a+a-2*a = 0 by intro; ring,mul_zero] using
      (((ht.add_const (∫ x, q x)).sub (hlim.const_mul 2)).const_mul C)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hdiff
  have hiq : Integrable (fun x => p m x + q x) := (hp m).add hq
  rw [← integral_sub (h1 m) h2,← integral_const_mul,← integral_add (hp m) hq,
    ← integral_sub hiq ((hg m).const_mul 2),← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((h1 m).sub (h2)).norm ((((hp m).add hq).sub ((hg m).const_mul 2)).const_mul C) ?_)
  filter_upwards [hs m] with x hx
  change ‖w x * p m x - w x * q x‖ ≤ C * (p m x + q x - 2 * min (p m x) (q x))
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (p m x - q x)]
  rcases le_or_gt ‖w x‖ C with hle | hlt
  · rw [show p m x + q x - 2 * min (p m x) (q x) = |p m x - q x| by
          rcases le_total (p m x) (q x) with h|h
          · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
          · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  simp [(hx hlt).1,(hx hlt).2]

def rho (u : FormVector 5) (s : Spins 5) (w : X → ℝ) (x : X) := w x * ‖u.value s x‖^2

structure Stable (u : FormVector 5) (s : Spins 5) (w : X → ℝ) : Prop where
  seq : ∀ m, Integrable (rho (mollifyFermion m u) s w)
  lim : Integrable (rho u s w)
  conv : Tendsto (fun m => ∫ x, rho (mollifyFermion m u) s w x)
    atTop (𝓝 (∫ x, rho u s w x))

variable {u : FormVector 5} {s : Spins 5} {w v : X → ℝ} {L : ℝ}

theorem Stable.add (hw : Stable u s w) (hv : Stable u s v) :
    Stable u s (fun x => w x + v x) := by
  have he (z) : rho z s (fun x => w x + v x) = rho z s w + rho z s v :=
    funext fun _ => add_mul ..
  constructor
  · intro m
    rw [he]
    exact (hw.seq m).add (hv.seq m)
  · rw [he]
    exact hw.lim.add hv.lim
  simp only [he,Pi.add_apply,integral_add (hw.seq _) (hv.seq _),integral_add hw.lim hv.lim]
  exact hw.conv.add hv.conv

theorem stable_sum {f : Fin 5 → X → ℝ} (h : ∀ i, Stable u s (f i)) :
    Stable u s (fun x => ∑ i, f i x) := by
  have he (z) : rho z s (fun x => ∑ i, f i x) = fun x => ∑ i, rho z s (f i) x :=
    funext fun _ => Finset.sum_mul ..
  constructor
  · intro m
    rw [he]
    exact integrable_finsetSum _ fun i _ => (h i).seq m
  · rw [he]
    exact integrable_finsetSum _ fun i _ => (h i).lim
  simp only [he,integral_finsetSum _ (fun i _ => (h i).seq _),
    integral_finsetSum _ (fun i _ => (h i).lim)]
  exact tendsto_finsetSum _ fun i _ => (h i).conv

private theorem outside (hs : SupportedInBox u L) (s : Spins 5) (m : ℕ) :
    ∀ᵐ x, x ∉ Metric.closedBall (0 : X) (max 0 (L+2)) →
      (mollifyFermion m u).value s x = 0 ∧ u.value s x = 0 := by
  filter_upwards [hs s] with x hx hn
  simp only [Metric.mem_closedBall,dist_zero_right,
    pi_norm_le_iff_of_nonneg (show 0 ≤ max 0 (L+2) from le_max_left _ _),not_forall,not_le] at hn
  obtain ⟨i,hi⟩ := hn
  have ht := (le_max_right 0 (L+2)).trans_lt hi
  have hr : mollifierRadius m ≤ 2 := div_le_self (by norm_num) (by simp)
  exact ⟨mollifyFermion_support m hs s x i (by linarith),hx ⟨i,by linarith⟩⟩

theorem stable_regular (hu : SobolevFermion u) (hs : SupportedInBox u L) (s : Spins 5)
    (hw : Measurable w) (hv : Continuous v) (hd : ∀ x, ‖w x‖ ≤ ‖v x‖) :
    Stable u s w := by
  have hz m := mollifyFermion_sobolev m hu hs
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) (max 0 (L+2))).exists_bound_of_continuousOn
    hv.continuousOn
  have hi m := ((hz m).1 s).norm.integrable_sq
  have ht := (mollifyFermion_strongH1 hu).1 s
  have hh := bounded_factor hi (hu.1 s).norm.integrable_sq (fun _ _ => sq_nonneg _)
    (fun _ => sq_nonneg _) (ht.integral_sq (fun m => (hz m).1 s) (hu.1 s))
    ((mollify_ae_tendsto (hu.1 s)).mono fun _ hx => hx.norm.pow 2) hw
    (C := max 0 C) (by
      intro m
      filter_upwards [outside hs s m] with x hx he
      obtain ⟨h1,h2⟩ := hx fun h => he.not_ge ((hd x).trans ((hC x h).trans (le_max_right _ _)))
      simp [h1,h2])
  exact ⟨hh.1,hh.2.1,hh.2.2⟩

theorem stable_moment (hu : SobolevFermion u) (hs : SupportedInBox u L) (s : Spins 5)
    (b d l : ℝ) {r : X → ℝ} (hr : Continuous r) :
    Stable u s (fun x => li5Moment b d l (r x)) := by
  refine stable_regular hu hs s (v := fun x => l * (r x-b)^2 - l/(2*d)) ?_ (by fun_prop) ?_
  · exact Measurable.ite (measurableSet_lt hr.measurable measurable_const) measurable_const
      (by fun_prop)
  intro x
  unfold li5Moment
  split
  · rw [norm_zero]; exact norm_nonneg _
  exact le_rfl

private def pairW (i j : Fin 5) (x : X) :=
  ((5/2 + ‖x i‖^2 + ‖x j‖^2)/2) / ‖x i - x j‖

private theorem stable_pair (hu : SobolevFermion u) (hs : SupportedInBox u L)
    (s : Spins 5) (i j : Fin 5) : Stable u s (pairW i j) := by
  by_cases hij : i = j
  · subst j
    have he : pairW i i = fun _ => 0 := by funext x; simp [pairW]
    rw [he]
    exact stable_regular hu hs s measurable_const (v := fun _ => 0) continuous_const
      (fun _ => le_rfl)
  let g := fun x : X => (5/2 + ‖x i‖^2 + ‖x j‖^2)/2
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) (max 0 (L+2))).exists_bound_of_continuousOn
    hg.continuousOn
  let p := fun (z : FormVector 5) (x : X) => ‖z.value s x‖^2 / ‖x i - x j‖
  have hz m := mollifyFermion_sobolev m hu hs
  have hi {z : FormVector 5} (h : SobolevFermion z) : Integrable (p z) :=
    pair_integrable i j hij (h.1 s) (h.2.1 s i) (h.2.2.1 s i)
  have hp (z : FormVector 5) (x : X) : 0 ≤ p z x := by unfold p; positivity
  have ha : ∀ᵐ x, Tendsto (fun m => p (mollifyFermion m u) x) atTop (𝓝 (p u x)) := by
    filter_upwards [mollify_ae_tendsto (hu.1 s)] with x hx
    exact (hx.norm.pow 2).div_const _
  have hh := bounded_factor (fun m => hi (hz m)) (hi hu) (fun _ => hp _) (hp _)
    ((mollifyFermion_strongH1 hu).pair hz hu s i j hij) ha hg.measurable (C := max 0 C) (by
      intro m
      filter_upwards [outside hs s m] with x hx he
      obtain ⟨h1,h2⟩ := hx fun h => he.not_ge ((hC x h).trans (le_max_right _ _))
      simp [p,h1,h2])
  have he (z : FormVector 5) : rho z s (pairW i j) = fun x => g x * p z x := by
    funext x
    unfold rho pairW g p
    ring
  constructor
  · intro m
    rw [he]
    exact hh.1 m
  · rw [he]
    exact hh.2.1
  simp only [he]
  exact hh.2.2

theorem stable_screen (hu : SobolevFermion u) (hs : SupportedInBox u L)
    (s : Spins 5) : Stable u s (screenedPotential 3 (5/2) li5Screen) := by
  let z := fun x : X => -(3 * ∑ i, ‖x i‖) - ∑ i, li5Screen ‖x i‖
  have h : Continuous z := by
    have hc := li5Screen_continuous
    unfold z
    fun_prop
  have he : screenedPotential 3 (5/2) li5Screen (N := 5) =
      fun x => (∑ i, ∑ j, pairW i j x) + z x := by
    funext x
    unfold screenedPotential removalPotential pairW z
    simp only [Finset.mul_sum]
    have hd (a b : ℝ) : 1/2 * (a/b) = a/2/b := by ring
    simp_rw [hd]
    ring
  rw [he]
  exact (stable_sum fun i => stable_sum fun j => stable_pair hu hs s i j).add
    (stable_regular hu hs s h.measurable h (fun _ => le_rfl))

theorem stable_first (hu : SobolevFermion u) (hs : SupportedInBox u L)
    (s : Spins 5) : Stable u s m₀ :=
  stable_moment hu hs s _ _ _ minRadius_lipschitz.continuous

theorem stable_second (hu : SobolevFermion u) (hs : SupportedInBox u L)
    (s : Spins 5) : Stable u s m₁ :=
  stable_moment hu hs s _ _ _ secondMinRadius_lipschitz.continuous

theorem stable_V (hu : SobolevFermion u) (hs : SupportedInBox u L)
    (s : Spins 5) : Stable u s V :=
  ((stable_screen hu hs s).add (stable_first hu hs s)).add (stable_second hu hs s)

end Limits

def avg (u : FormVector 5) (w : X → ℝ) := ∑ s, ∫ x, rho u s w x

theorem smooth_total (u : FormVector 5) (h : SmoothState u)
    (hi : ∀ s, Integrable (rho u s V)) :
    (-(57233/1000)+77/2) * formMass u ≤
      (∑ i, qBetaScreenedAt 3 (5/2) li5Screen u i) + avg u V := by
  have hv : 77/2 * formMass u - avg u V ≤ ∑ i, reserveAt u i := by
    rw [formMass,avg,Finset.mul_sum,← Finset.sum_sub_distrib]
    simp only [reserveAt]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (i : Fin 5) (s : Spins 5) => ∫ x : X, cost (x i) (gradAt u s i x))]
    exact Finset.sum_le_sum fun s _ => component_lower h s (hi s)
  linarith only [smooth_occupation u h,hv]

theorem compact_total {u : FormVector 5} {L : ℝ} (hu : SobolevFermion u)
    (hs : SupportedInBox u L) :
    (-(57233/1000)+77/2) * formMass u ≤
      (∑ i, qBetaScreenedAt 3 (5/2) li5Screen u i) + avg u V := by
  have hv m := mollifyFermion_sobolev m hu hs
  have hm := (mollifyFermion_strongH1 hu).mass hv hu
  have he (i : Fin 5) :
      Tendsto (fun m => qBetaScreenedAt 3 (5/2) li5Screen (mollifyFermion m u) i)
        atTop (𝓝 (qBetaScreenedAt 3 (5/2) li5Screen u i)) :=
    mollifyFermion_screenedAt_tendsto hu hs 3 (5/2) li5Screen_continuous i
  have ht : Tendsto (fun m => avg (mollifyFermion m u) V) atTop (𝓝 (avg u V)) :=
    tendsto_finsetSum _ fun s _ => (stable_V hu hs s).conv
  refine le_of_tendsto_of_tendsto (hm.const_mul _) ((tendsto_finsetSum _ fun i _ =>
    he i).add ht) (Eventually.of_forall fun m => ?_)
  exact smooth_total _ ⟨hv m,mollifyFermion_smooth m hu,mollifyFermion_compact m hs,
    mollifyFermion_derivative m hu⟩ (fun s => (stable_V hu hs s).seq m)

theorem avg_add {u : FormVector 5} {v w : X → ℝ}
    (hv : ∀ s, Integrable (rho u s v)) (hw : ∀ s, Integrable (rho u s w)) :
    avg u (fun x => v x + w x) = avg u v + avg u w := by
  rw [avg,avg,avg,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add (hv s) (hw s)]
  exact integral_congr_ae (Eventually.of_forall fun _ => add_mul ..)

attribute [local irreducible] fermionGraph fermionGraphValue graphComponent energy

theorem cut_lower (F : fermionGraph 5) (k : ℕ) :
    (-(57233/1000)+77/2) * ‖fermionGraphValue 5 (cutState F k)‖^2 ≤
      qBetaScreenedSum 3 (5/2) li5Screen (cutState F k) +
      (weightedMass (cutState F k) (screenedPotential 3 (5/2) li5Screen) +
        weightedMass (cutState F k) m₀ + weightedMass (cutState F k) m₁) := by
  let u := graphFormVector (cutState F k)
  have hu := graphFormVector_sobolev (cutState F k)
  have hs : SupportedInBox u (2 * truncationRadius k) := by
    intro s
    filter_upwards [cut_support F k s] with x hx h
    obtain ⟨i,hi⟩ := h
    simp only [u,graphFormVector_value_eq]
    exact (hx (fun h => hi.not_ge (h i))).1
  have he : formMass u = ‖fermionGraphValue 5 (cutState F k)‖^2 := by
    simp only [u,formMass,graphFormVector_value_eq,graph_mass_integral]
  have hw (w : X → ℝ) : avg u w = weightedMass (cutState F k) w := by
    simp only [u,avg,rho,graphFormVector_value_eq,weightedMass]
  have hh := compact_total hu hs
  have hv (s) := stable_screen hu hs s
  have h₀ (s) := stable_first hu hs s
  have h₁ (s) := stable_second hu hs s
  unfold V at hh
  rw [avg_add (fun s => ((hv s).add (h₀ s)).lim) (fun s => (h₁ s).lim),
    avg_add (fun s => (hv s).lim) (fun s => (h₀ s).lim),hw,hw,hw,he] at hh
  exact hh

theorem bounded_screen : ∃ B : ℝ, ∀ r, 0 ≤ r → ‖li5Screen r‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 20)).exists_bound_of_continuousOn
    li5Screen_continuous.continuousOn
  refine ⟨B,fun r hr => ?_⟩
  rcases le_total r 20 with h|h
  · exact hB r ⟨hr,h⟩
  rw [li5Screen_tail r h,← li5Screen_tail 20 le_rfl]
  exact hB _ ⟨by norm_num,le_rfl⟩

end Li5Removal

open Li5Removal RealHamiltonian
attribute [local irreducible] E energy fermionGraph fermionGraphValue graphComponent

theorem li5_cut_margin {e : ℝ} {F : fermionGraph 5} (hF : WeakEigen 3 e F)
    (he : e ≤ energy 3 4) (hU : e ≤ -(374851/50000)) (k : ℕ) :
    191/20000 * ‖fermionGraphValue 5 (cutState F k)‖^2 ≤
      (removalConstant (5/2) 5 + 19844120955/44878228816) * tailMass F k := by
  obtain ⟨_,hB⟩ := bounded_screen
  have hr := screened_weighted_removal (n := 4) (β := 5/2) (by norm_num) (by norm_num)
    hF he hU li5Screen_continuous hB k
  have hl := cut_lower F k
  have h₀ : weightedMass (cutState F k) m₀ ≤ (2407/10000)/(2*(22189/6250)) * tailMass F k :=
    li5_cut_moment_first hF hU k
  have h₁ : weightedMass (cutState F k) m₁ ≤ (5161/10000)/(2*(126409/200000)) * tailMass F k :=
    li5_cut_moment_second hF hU k
  simp only [Nat.reduceAdd] at hr
  linarith only [hr,hl,h₀,h₁]

theorem real_li5_not_hasEigen :
    ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 3 5 := by
  intro h
  obtain ⟨e,he,F,hn,hF⟩ := normalized_threshold_eigenstate h
  change e ≤ E 3 4 at he
  have hU := he.trans real_li_anion_upper
  rw [E_eq_variational,Nat.cast_ofNat] at he
  rw [Nat.cast_ofNat] at hF
  have hlim := le_of_tendsto_of_tendsto ((cutState_mass_tendsto F hn).const_mul (191/20000))
    ((tailMass_tendsto_zero F).const_mul (removalConstant (5/2) 5 + 19844120955/44878228816))
    (Eventually.of_forall (li5_cut_margin hF he hU))
  norm_num at hlim

end W4Ionization.Unconditional
end
