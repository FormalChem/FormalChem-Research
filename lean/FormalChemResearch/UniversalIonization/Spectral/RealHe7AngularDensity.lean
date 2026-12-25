module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7OneGround
public import FormalChemResearch.UniversalIonization.Spectral.RealHeAngularWeight

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

def corr (f : Orb) := ∫ x, (HeliumSharp.radialPotential ‖x‖ * ‖f x‖ ^ 2 +
  (1/(20 * (Real.sqrt (‖x‖ ^ 2 + 2)) ^ 3)) * ‖(f x - f (-x))/2‖ ^ 2)

namespace OrbAngular

def w (x : Space) := 1 / Real.sqrt (‖x‖^2+2)
def b (x : Space) := 1 / (20 * (Real.sqrt (‖x‖^2+2))^3)

private theorem bounds (x : Space) : w x ∈ Set.Icc (0:ℝ) 1 ∧ b x ∈ Set.Icc (0:ℝ) 1 := by
  have h : 1 ≤ Real.sqrt (‖x‖^2+2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖x‖])
  have h' : 1 ≤ Real.sqrt (‖x‖^2+2) ^ 3 := one_le_pow₀ h
  unfold w b
  refine ⟨⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by simpa using h)⟩,
    ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩⟩
  linarith only [h']

def odd : Orb →L[ℂ] Orb :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ Orb -
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Space => -x)
      (Measure.measurePreserving_neg volume)).toContinuousLinearMap)

private theorem odd_ae (f : Orb) : ∀ᵐ x, odd f x = (f x - f (-x))/2 := by
  have hp : MeasurePreserving (fun x : Space => -x) := Measure.measurePreserving_neg _
  let g := Lp.compMeasurePreserving _ hp f
  filter_upwards [Lp.coeFn_smul (2⁻¹:ℂ) (f-g), Lp.coeFn_sub f g,
    Lp.coeFn_compMeasurePreserving f hp] with x hx hy hz
  refine hx.trans ?_
  change g x = _ at hz
  simp only [Pi.smul_apply,smul_eq_mul,hy,Pi.sub_apply,hz,Function.comp_apply,div_eq_mul_inv,mul_comm]

private theorem weight_int (d : Space → ℝ) (hd : Measurable d)
    (hb : ∀ x, d x ∈ Set.Icc (0:ℝ) 1) (f : Orb) :
    Integrable (fun x => d x * ‖f x‖^2) := by
  refine (Lp.memLp f).norm.integrable_sq.mono_nonneg
    (hd.aestronglyMeasurable.mul (Lp.memLp f).norm.integrable_sq.aestronglyMeasurable)
    (Eventually.of_forall fun x => mul_nonneg (hb x).1 (sq_nonneg _)) ?_
  exact Eventually.of_forall fun x => mul_le_of_le_one_left (sq_nonneg _) (hb x).2

private theorem weight_cont (d : Space → ℝ) (hd : Measurable d)
    (hb : ∀ x, d x ∈ Set.Icc (0:ℝ) 1) :
    Continuous (fun f : Orb => ∫ x, d x * ‖f x‖^2) := by
  let F (f : Orb) (x : Space) := Real.sqrt (d x) • f x
  have hs (f : Orb) (x) : ‖F f x‖^2 = d x * ‖f x‖^2 := by
    unfold F
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hb x).1]
  have hm (f : Orb) : MemLp (F f) 2 := by
    apply (memLp_two_iff_integrable_sq_norm
      ((hd.sqrt.aestronglyMeasurable).smul (Lp.memLp f).aestronglyMeasurable)).mpr
    change Integrable (fun x => ‖F f x‖^2)
    simp_rw [hs]
    exact weight_int d hd hb f
  let T (f) := (hm f).toLp _
  have he (f) : ‖T f‖^2 = ∫ x, d x * ‖f x‖^2 := by
    unfold T
    rw [OAI.Coulomb.norm_toLp_sq_complex]
    simp_rw [hs]
  have hc : LipschitzWith 1 T := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    have ht : T f - T g = T (f-g) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (T f) (T g), (hm f).coeFn_toLp, (hm g).coeFn_toLp,
        (hm (f-g)).coeFn_toLp, Lp.coeFn_sub f g] with x h1 h2 h3 h4 h5
      refine h1.trans (Eq.trans ?_ h4.symm)
      change T f x = _ at h2
      change T g x = _ at h3
      simp only [Pi.sub_apply,h2,h3,F,h5,smul_sub]
    simp only [dist_eq_norm,ht,NNReal.coe_one,one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [he, lp_norm_sq (f-g)]
    exact integral_mono (weight_int d hd hb _) (Lp.memLp _).norm.integrable_sq
      (fun x => mul_le_of_le_one_left (sq_nonneg _) (hb x).2)
  simp_rw [← he]
  exact hc.continuous.norm.pow 2

private theorem split (f : OrbH) :
    corr (v1 f) = ‖orbRoot f‖^2 - (∫ x, w x * ‖v1 f x‖^2) + (∫ x, b x * ‖odd (v1 f) x‖^2) := by
  have hi : Integrable (fun x => ‖v1 f x‖^2 / ‖x‖) :=
    linear_coulomb_integrable (ContinuousLinearMap.id ℝ Space) spaceDirections (fun _ => rfl)
      (Lp.memLp (v1 f)) (fun a => Lp.memLp (f.val (some a))) ((mem_weakGraph _ _).mp f.property)
  have hw := weight_int w (by unfold w; fun_prop) (fun x => (bounds x).1) (v1 f)
  have hb := weight_int b (by unfold b; fun_prop) (fun x => (bounds x).2) (odd (v1 f))
  rw [orbRoot_sq,nuc1,← integral_sub hi hw, ← integral_add (hi.sub' hw) hb]
  apply integral_congr_ae
  filter_upwards [odd_ae (v1 f)] with x hx
  simp only [hx,w,b,HeliumSharp.radialPotential]
  ring

theorem continuous_corr : Continuous (fun f : OrbH => corr (v1 f)) := by
  have hv : Continuous v1 := (weakGraphValue spaceDirections).continuous
  simp_rw [split]
  exact ((orbRoot.continuous.norm.pow 2).sub
    ((weight_cont w (by unfold w; fun_prop) (fun x => (bounds x).1)).comp hv)).add
      ((weight_cont b (by unfold b; fun_prop) (fun x => (bounds x).2)).comp
        (odd.continuous.comp hv))

private theorem bump : ∃ u ∈ OrbApprox.tests, ⟪e0,v1 u⟫_ℂ ≠ 0 := by
  obtain ⟨f,hf,_⟩ := orb_1s_weak
  obtain ⟨u,hu,ht⟩ := orb_smooth_dense f
  have h := (tendsto_const_nhds (x := e0)).inner (𝕜 := ℂ)
    (((weakGraphValue spaceDirections).continuous.tendsto _).comp hu)
  change Tendsto (fun n => ⟪e0,v1 (u n)⟫_ℂ) atTop (𝓝 ⟪e0,v1 f⟫_ℂ) at h
  have hm : ‖e0‖^2 = 1 := by rw [← hyd1s_two]; exact hyd1s_norm_sq (by norm_num)
  rw [hf, he_inner_one hm] at h
  obtain ⟨n,hn⟩ := (h.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))).exists
  exact ⟨u n,ht n,hn⟩

theorem dense_perp (f : OrbH) (hf : ⟪e0,v1 f⟫_ℂ = 0) :
    ∃ u : ℕ → OrbH, Tendsto u atTop (𝓝 f) ∧
      ∀ n, u n ∈ OrbApprox.tests ∧ ⟪e0,v1 (u n)⟫_ℂ = 0 := by
  obtain ⟨k,⟨b',hs,hc,he⟩,hk⟩ := bump
  obtain ⟨u,hu,ht⟩ := orb_smooth_dense f
  let z (n) := ⟪e0,v1 (u n)⟫_ℂ / ⟪e0,v1 k⟫_ℂ
  have hv : Tendsto (fun n => v1 (u n)) atTop (𝓝 (v1 f)) :=
    ((weakGraphValue spaceDirections).continuous.tendsto _).comp hu
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa only [hf, zero_div] using
      ((tendsto_const_nhds (x := e0)).inner (𝕜 := ℂ) hv).div_const ⟪e0,v1 k⟫_ℂ
  refine ⟨fun n => u n - z n • k, ?_, fun n => ?_⟩
  · simpa only [zero_smul,sub_zero] using hu.sub (hz.smul (tendsto_const_nhds (x := k)))
  constructor
  · obtain ⟨g,hg,hg',he'⟩ := ht n
    refine ⟨fun x => g x - z n * b' x,hg.sub (contDiff_const.mul hs),
      hg'.sub hc.mul_left, ?_⟩
    filter_upwards [he,he',Lp.coeFn_sub (v1 (u n)) (z n • v1 k),
      Lp.coeFn_smul (z n) (v1 k)] with x h1 h2 h3 h4
    refine h3.trans ?_
    simp only [Pi.sub_apply,h2,h4,Pi.smul_apply,h1,smul_eq_mul]
  · change ⟪e0,v1 (u n) - z n • v1 k⟫_ℂ = 0
    rw [inner_sub_right,inner_smul_right,div_mul_cancel₀ _ hk,sub_self]

theorem smooth {u : OrbH} (hu : u ∈ OrbApprox.tests) (hp : ⟪e0,v1 u⟫_ℂ = 0) :
    corr (v1 u) ≤ 6/25 * gradSq u := by
  obtain ⟨g,hs,hc,he⟩ := hu
  have hzero : (∫ x, (Real.exp (-2 * ‖x‖) : ℂ) * g x) = 0 := by
    have hne : (Real.sqrt (8 / Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    apply mul_left_cancel₀ hne
    rw [mul_zero,← hp,orb_inner,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he, he1sOrbital_mem.coeFn_toLp] with x hx hy
    change e0 x = _ at hy
    simp only [hx,hy,he1sOrbital,Complex.star_def,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,mul_assoc]
  have h := real_he3_angular_weight_coercivity g hs hc hzero
  have hd (i : Fin 3) (_ : i ∈ Finset.univ) :
      Integrable (fun x => ‖lineDeriv ℝ g x (spaceDirections i)‖ ^ 2) :=
    ((Lp.memLp (u.val (some i))).norm.integrable_sq).congr
      ((orb_deriv_ae hs hc he i).mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
  rw [integral_finsetSum _ hd,← orb_grad_smooth hs hc he] at h
  have hn : MeasurePreserving (fun x : Space => -x) := Measure.measurePreserving_neg _
  unfold corr
  rw [integral_congr_ae (show (fun x => HeliumSharp.radialPotential ‖x‖ * ‖v1 u x‖ ^ 2 +
      (1/(20 * (Real.sqrt (‖x‖ ^ 2 + 2)) ^ 3)) * ‖(v1 u x - v1 u (-x))/2‖ ^ 2) =ᵐ[volume]
      (fun x => HeliumSharp.radialPotential ‖x‖ * ‖g x‖ ^ 2 +
      (1/(20 * (Real.sqrt (‖x‖ ^ 2 + 2)) ^ 3)) * ‖(g x - g (-x))/2‖ ^ 2) by
        filter_upwards [he,hn.quasiMeasurePreserving.ae he] with x hx hy
        rw [hx,hy])]
  linarith only [h]

end OrbAngular

theorem angular_h1 (f : OrbH) (h : perpZ 2 (v1 f)) : corr (v1 f) ≤ 6/25 * gradSq f := by
  rw [perpZ,hyd1s_two] at h
  obtain ⟨u,hu,hs⟩ := OrbAngular.dense_perp f h
  exact le_of_tendsto_of_tendsto ((OrbAngular.continuous_corr.tendsto _).comp hu)
    (((continuous_gradSq.tendsto _).comp hu).const_mul (6/25))
    (Eventually.of_forall fun n => OrbAngular.smooth (hs n).1 (hs n).2)

end
end AtomicIonization.Unconditional
