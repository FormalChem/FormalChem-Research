module

public import FormalChemResearch.UniversalIonization.Spectral.RealHeConstrainedRadial
public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenAngular

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Filter Set OAI.CoulombAtom HydrogenAngular
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

namespace HeAngular

variable {f : Space → ℂ}

def correction (r : ℝ) := 1 / (20 * (Real.sqrt (r^2+2))^3)
def oddPart (f : Space → ℂ) (x : Space) := (f x - f (-x)) / 2
def weight (f : Space → ℂ) (x : Space) :=
  HeliumSharp.radialPotential ‖x‖ * ‖f x‖^2 + correction ‖x‖ * ‖oddPart f x‖^2

private lemma weight_int (hf : Continuous f) (hk : HasCompactSupport f) :
    Integrable (weight f) := by
  have hn : HasCompactSupport (fun x => f (-x)) :=
    hk.comp_homeomorph (LinearIsometryEquiv.neg ℝ (E := Space)).toHomeomorph
  have ho : Integrable (fun x => correction ‖x‖ * ‖oddPart f x‖^2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold correction oddPart
      fun_prop (disch := intros; positivity)
    refine HasCompactSupport.intro (hk.isCompact.union hn.isCompact) fun x hx => ?_
    rw [mem_union, not_or] at hx
    have h : f (-x) = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => f (-y)) hx.2
    simp [oddPart,h,image_eq_zero_of_notMem_tsupport hx.1]
  have hs : Integrable (fun x => (1 / Real.sqrt (‖x‖^2+2)) * ‖f x‖^2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop (disch := intros; positivity)
    refine HasCompactSupport.intro hk.isCompact fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  refine (((potential_integrable hf hk).sub hs).add ho).congr ?_
  filter_upwards with x
  simp only [weight,potential,HeliumSharp.radialPotential,Pi.add_apply,Pi.sub_apply]
  ring

open MvPolynomial in
private lemma wave_constant (a : Label) (ha : a ∈ below 1) (x : Space) :
    wave a x = wave a 0 := by
  have h : a.1 = 0 := Nat.lt_one_iff.mp ((mem_below a 1).mp ha)
  have hp := (solid_spec a).1
  rw [h, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
  unfold wave HydrogenAngular.value
  rw [hp]
  simp

private lemma profile_orth (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (ho : (∫ x : Space, (Real.exp (-2 * ‖x‖) : ℂ) * f x) = 0)
    (a : Label) (ha : a ∈ below 1) :
    (∫ r in Ioi (0:ℝ), ((r * Real.exp (-2*r) : ℝ) : ℂ) * (profile a hf hk).val r) = 0 := by
  have hi : Integrable (fun x : Space => (Real.exp (-2 * ‖x‖) : ℂ) * f x) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have := hf.continuous
      fun_prop
    refine HasCompactSupport.intro hk.isCompact fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [polar_integral hi] at ho
  conv_rhs => rw [← mul_zero (conj (wave a 0)), ← ho, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  simp only [profile_eq, wave_constant a ha, norm_smul, unit, Real.norm_eq_abs,
    abs_of_pos hr,mul_one,integral_const_mul,Complex.real_smul,Complex.ofReal_pow,
    Complex.ofReal_mul]
  ring

def antipode (s : Sphere) : Sphere := ⟨-s.val, by simp⟩

private lemma antipode_cont : Continuous antipode :=
  continuous_subtype_val.neg.subtype_mk _

open scoped Pointwise in
private lemma antipode_invariant : Measure.map antipode surface = surface := by
  ext S hS
  rw [Measure.map_apply antipode_cont.measurable hS,
    Measure.toSphere_apply' _ (antipode_cont.measurable hS),Measure.toSphere_apply' _ hS]
  congr 1
  let A : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have he : Ioo (0:ℝ) 1 • (Subtype.val '' (antipode ⁻¹' S)) =
      A ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' S)) := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨s,hs,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨antipode s,hs,rfl⟩,(map_smul A r s.val).symm⟩
    · rintro ⟨r,hr,_,⟨s,hs,rfl⟩,he⟩
      have h : antipode (antipode s) = s := Subtype.ext (neg_neg _)
      refine ⟨r,hr,_,⟨antipode s,show antipode (antipode s) ∈ S by rwa [h],rfl⟩,A.injective ?_⟩
      rw [map_smul, show A (antipode s).val = s.val from neg_neg _]
      exact he
  rw [he, A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding]

private lemma odd_le (hf : Continuous f) (r : ℝ) :
    mass (slice (oddPart f) r) ≤ mass (residue 1 (slice f r)) := by
  let g := residue 1 (slice f r)
  have hg : Continuous g := residue_cont 1 (slice_cont hf r)
  have he (s : Sphere) : slice (oddPart f) r s = (g s - g (antipode s)) / 2 := by
    have h : (∑ a ∈ below 1, coefficient a (slice f r) * wave a (antipode s).val) =
        ∑ a ∈ below 1, coefficient a (slice f r) * wave a s.val := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [wave_constant a ha, wave_constant a ha s.val]
    unfold g residue
    rw [h]
    simp [slice,oddPart,antipode]
  have hm : (∫ s, ‖g (antipode s)‖^2 ∂surface) = ∫ s, ‖g s‖^2 ∂surface := by
    have h := integral_map (μ := surface) antipode_cont.measurable.aemeasurable
      (hg.norm.pow 2).aestronglyMeasurable
    rwa [antipode_invariant,eq_comm] at h
  have h1 : Integrable (fun s => ‖g s‖^2) surface := sphere_int (hg.norm.pow 2)
  have h2 : Integrable (fun s => ‖g (antipode s)‖^2) surface := sphere_int ((hg.comp antipode_cont).norm.pow 2)
  calc
    mass (slice (oddPart f) r) ≤
        ∫ s, (‖g s‖^2 + ‖g (antipode s)‖^2) / 2 ∂surface := by
      unfold mass
      simp_rw [he]
      have := antipode_cont
      refine integral_mono (sphere_int (by fun_prop)) ((h1.add h2).div_const _) fun s => ?_
      rw [norm_div,Complex.norm_ofNat]
      change (‖g s - g (antipode s)‖ / 2)^2 ≤ (‖g s‖^2 + ‖g (antipode s)‖^2) / 2
      linarith only [parallelogram_law_with_norm ℝ (g s) (g (antipode s)),
        sq_nonneg ‖g s + g (antipode s)‖]
    _ = mass (residue 1 (slice f r)) := by
      rw [integral_div,integral_add h1 h2,hm]
      change _ = ∫ s, ‖g s‖^2 ∂surface
      ring

-- Compare both channels in the normalization of HydrogenAngular.form.
-- The same Coulomb term on both sides will cancel after polar integration.
def low (r : ℝ) := 25/12 * (r - r^2 / Real.sqrt (r^2+2)) - r

private lemma low_eq {r : ℝ} (hr : 0 < r) :
    low r = 25/12 * (r^2 * HeliumSharp.radialPotential r) - r := by
  unfold low HeliumSharp.radialPotential
  field_simp

private lemma ray_int {p : ℝ → ℂ} (hp : Continuous p) (hk : HasCompactSupport p)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun r => g r * ‖p r‖^2) dr := by
  apply Integrable.integrableOn
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  refine HasCompactSupport.intro hk.isCompact fun r hr => ?_
  simp [image_eq_zero_of_notMem_tsupport hr]

private lemma low_int (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (a : Label) :
    Integrable (fun r => low r * ‖amp a f r‖^2) dr :=
  ray_int (amp_smooth a hf).continuous (amp_compact a hk)
    (by unfold low; fun_prop (disch := intros; positivity))

private lemma low_bound (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (ho : (∫ x : Space, (Real.exp (-2 * ‖x‖) : ℂ) * f x) = 0)
    (a : Label) (ha : a ∈ below 1) :
    (∫ r, low r * ‖amp a f r‖^2 ∂dr) ≤ radialForm a.1 (profile a hf hk).val := by
  let u := profile a hf hk
  have h := real_he3_constrained_radial_weight u (profile_orth hf hk ho a ha)
  have h0 : a.1 = 0 := Nat.lt_one_iff.mp ((mem_below a 1).mp ha)
  have he (r : ℝ) : ‖u.val r‖^2 = r^2 * ‖amp a f r‖^2 := by
    simp only [u,profile,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hi : Integrable (fun r => HeliumSharp.radialPotential r * ‖u.val r‖^2) dr := by
    have h' := ray_int (amp_smooth a hf).continuous (amp_compact a hk)
      (g := fun r => r - r^2 / Real.sqrt (r^2+2)) (by fun_prop (disch := intros; positivity))
    refine h'.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    change 0 < r at hr
    rw [he,HeliumSharp.radialPotential]
    field_simp
  have hj : Integrable (fun r => r * ‖amp a f r‖^2) dr :=
    ray_int (amp_smooth a hf).continuous (amp_compact a hk) continuous_id
  have hd : Integrable (fun r => ‖deriv u.val r‖^2) dr :=
    (((u.property.1.continuous_deriv (by simp)).memLp_of_hasCompactSupport (μ := volume)
      (p := 2) u.property.2.1.deriv).norm.integrable_sq).integrableOn
  calc
    _ = 25/12 * (∫ r, HeliumSharp.radialPotential r * ‖u.val r‖^2 ∂dr) -
        ∫ r, r * ‖amp a f r‖^2 ∂dr := by
      rw [← integral_const_mul,← integral_sub (hi.const_mul _) hj]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [low_eq hr,he]
      ring
    _ ≤ (∫ r, ‖deriv u.val r‖^2 ∂dr) / 2 - ∫ r, r * ‖amp a f r‖^2 ∂dr := by
      refine sub_le_sub ?_ le_rfl
      unfold dr
      linarith only [h]
    _ = radialForm a.1 (profile a hf hk).val := by
      rw [← integral_div,← integral_sub (hd.div_const _) hj,h0]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      change 0 < r at hr
      change ‖deriv u.val r‖^2 / 2 - r * ‖amp a f r‖^2 = ‖deriv u.val r‖^2 / 2 +
        ((↑(0:ℕ) : ℝ) * ((↑(0:ℕ) : ℝ)+1)/(2*r^2)-1/r)*‖u.val r‖^2
      rw [he]
      norm_num
      field_simp
      ring

private lemma high_int (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (fun z : Sphere × ℝ => (9/8-z.2)*‖high 1 f z.1 z.2‖^2) product :=
  high_integrable 1 hf hk (G := fun r u _ => (9/8-r)*‖u‖^2) (by fun_prop) (by simp)

private lemma hardy {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hk : HasCompactSupport p) :
    (∫ r, (9/8-r)*‖p r‖^2 ∂dr) ≤ ∫ r, rayCost 1 p r ∂dr := by
  let B (r : ℝ) := r/4 * ‖p r‖^2
  have hs : ContDiff ℝ 1 B := ((contDiff_id.div_const (4:ℝ)).mul (hp.norm_sq ℂ)).of_le (by simp)
  have hb : HasCompactSupport B := HasCompactSupport.intro hk.isCompact fun r hr => by
    simp [B,image_eq_zero_of_notMem_tsupport hr]
  have h := hb.integral_Ioi_deriv_eq hs 0
  rw [show B 0 = 0 by simp [B],neg_zero] at h
  have hi : Integrable (deriv B) dr :=
    ((hs.continuous_deriv le_rfl).integrable_of_hasCompactSupport hb.deriv).integrableOn
  have hj : Integrable (fun r => (9/8-r)*‖p r‖^2) dr := ray_int hp.continuous hk (by fun_prop)
  conv_rhs => rw [← add_zero (∫ r, rayCost 1 p r ∂dr),← h,
    ← integral_add (rayCost_integrable 1 hp hk) hi]
  refine integral_mono hj ((rayCost_integrable 1 hp hk).add hi) fun r => ?_
  have hd := (hp.differentiable (by simp) r).hasDerivAt
  have hB : HasDerivAt B (1/4*‖p r‖^2+r/4*(2 * ⟪p r,deriv p r⟫_ℝ)) r :=
    ((hasDerivAt_id' r).div_const 4).mul hd.norm_sq
  have hsq := sq_nonneg ‖(1/2:ℝ) • p r + r • deriv p r‖
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right] at hsq
  rw [hB.deriv]
  simp only [rayCost,spectralWeight,Nat.cast_one,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    at hsq ⊢
  linarith only [hsq]

private lemma high_bound (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    (∫ r, ∫ s, (9/8-r)*‖high 1 f s r‖^2 ∂surface ∂dr) ≤
      ∫ s, radialForm 1 (tailProfile 1 hf hk s).val ∂surface := by
  have hi := high_int hf hk
  have hj := high_cost_integrable 1 hf hk
  have he (s : Sphere) : radialForm 1 (tailProfile 1 hf hk s).val =
      ∫ r, rayCost 1 (high 1 f s) r ∂dr :=
    (rayCost_form _ (high_smooth 1 hf s) (high_compact 1 s hk)).symm
  simp_rw [he]
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  exact integral_mono hi.integral_prod_left hj.integral_prod_left
    fun s => hardy (high_smooth 1 hf s) (high_compact 1 s hk)

private lemma sphere_weight (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∫ s : Sphere, weight f (r • s.val) ∂surface) =
      HeliumSharp.radialPotential r * mass (slice f r) +
        correction r * mass (slice (oddPart f) r) := by
  have ho : Continuous (oddPart f) := by unfold oddPart; fun_prop
  have h := slice_cont hf r
  have h' := slice_cont ho r
  simp only [weight,norm_smul,unit,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  change (∫ s, HeliumSharp.radialPotential r * ‖slice f r s‖^2 +
      correction r * ‖slice (oddPart f) r s‖^2 ∂surface) = _
  rw [integral_add (sphere_int (by fun_prop)) (sphere_int (by fun_prop)),
    integral_const_mul,integral_const_mul]
  rfl

private lemma sphere_bound (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    25/12 * (r^2 • ∫ s : Sphere, weight f (r • s.val) ∂surface) -
        (r^2 • ∫ s : Sphere, potential f (r • s.val) ∂surface) ≤
      (∑ a ∈ below 1, low r * ‖amp a f r‖^2) +
        (∫ s, (9/8-r)*‖high 1 f s r‖^2 ∂surface) := by
  have ho := odd_le hf r
  have hp : 0 ≤ correction r := by unfold correction; positivity
  have hn : 0 ≤ mass (residue 1 (slice f r)) := integral_nonneg fun _ => sq_nonneg _
  have hw : 25/12 * (r^2*(HeliumSharp.radialPotential r + correction r)) ≤ 9/8 := by
    have h := HeliumSharp.nonradial_weight_bound r hr
    unfold correction
    linarith only [h]
  have hu := mul_le_mul_of_nonneg_right hw hn
  have hodd := mul_le_mul_of_nonneg_left ho (show 0 ≤ 25/12 * r^2 * correction r by positivity)
  rw [sphere_weight hf hr,potential_sphere hr,smul_eq_mul,mass_split 1 (slice_cont hf r),
    ← Finset.mul_sum,integral_const_mul,low_eq hr]
  change 25/12 * (r^2 * (HeliumSharp.radialPotential r *
      ((∑ a ∈ below 1, ‖amp a f r‖^2) + mass (residue 1 (slice f r))) +
      correction r * mass (slice (oddPart f) r))) -
      r * ((∑ a ∈ below 1, ‖amp a f r‖^2) + mass (residue 1 (slice f r))) ≤
      (25/12 * (r^2 * HeliumSharp.radialPotential r) - r) * (∑ a ∈ below 1, ‖amp a f r‖^2) +
        (9/8-r) * mass (residue 1 (slice f r))
  linarith only [hu,hodd]

private lemma total_bound (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (ho : (∫ x : Space, (Real.exp (-2 * ‖x‖) : ℂ) * f x) = 0) :
    25/12 * (∫ x, weight f x) - (∫ x, potential f x) ≤ form f := by
  have hi := weight_int hf.continuous hk
  have hj := potential_integrable hf.continuous hk
  have hl (a : Label) (_ : a ∈ below 1) := low_int hf hk a
  have hh := (high_int hf hk).integral_prod_right
  refine le_trans ?_ (le_trans (add_le_add (Finset.sum_le_sum (low_bound hf hk ho))
    (high_bound hf hk)) (form_lower 1 hf hk))
  rw [polar_integral hi, polar_integral hj, ← integral_const_mul,
    ← integral_sub ((polar_integrable hi).const_mul _) (polar_integrable hj),
    ← integral_finsetSum _ hl, ← integral_add (integrable_finsetSum _ hl) hh]
  refine integral_mono_ae (((polar_integrable hi).const_mul _).sub (polar_integrable hj))
    ((integrable_finsetSum _ hl).add hh) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  exact sphere_bound hf.continuous hr

end HeAngular

theorem real_he3_angular_weight_coercivity
    (f : OAI.CoulombAtom.Space → ℂ)
    (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (horth : (∫ x : OAI.CoulombAtom.Space,
        (Real.exp (-2 * ‖x‖) : ℂ) * f x) = 0) :
    (1 / 200 : ℝ) * (∫ x : OAI.CoulombAtom.Space,
        ∑ a : Fin 3, ‖lineDeriv ℝ f x (OAI.CoulombAtom.spaceDirections a)‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x : OAI.CoulombAtom.Space,
        ∑ a : Fin 3, ‖lineDeriv ℝ f x (OAI.CoulombAtom.spaceDirections a)‖ ^ 2) -
      (33 / 16 : ℝ) * (∫ x : OAI.CoulombAtom.Space,
        (HeliumSharp.radialPotential ‖x‖ * ‖f x‖ ^ 2 +
         (1 / (20 * (Real.sqrt (‖x‖ ^ 2 + 2)) ^ 3)) * ‖(f x - f (-x)) / 2‖ ^ 2)) := by
  have h := HeAngular.total_bound hf hK horth
  unfold form at h
  have hd (x : Space) (a : Fin 3) : lineDeriv ℝ f x (spaceDirections a) = d a f x :=
    (hf.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp_rw [hd]
  change (1/200:ℝ)*(∫ x, kinetic f x) ≤ (1/2:ℝ)*(∫ x, kinetic f x) -
    33/16*(∫ x, HeAngular.weight f x)
  rw [← HeliumSharp.gradient_coefficient]
  linarith only [h]

end
end AtomicIonization.Unconditional
