module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Angular.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 800000
set_option maxHeartbeats 1200000
open Set
namespace LiAngular
open HydrogenAngular LiModes LiScreen
theorem allowed_profile {f : OrbH} {g : Space → ℂ} (hf : perpZ 3 (v1 f)) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hv : (v1 f : Space → ℂ) =ᵐ[volume] g) : allowed true (profile zeroMode hs hc).val := by
  let w := profile zeroMode hs hc
  refine ⟨w.property.1,w.property.2.1,w.property.2.2,fun _ => ?_⟩
  obtain ⟨z,_,he⟩ := hyd_phase
  have hm := ((Lp.memLp (hyd1s 3)).const_mul z).ae_eq he.symm
  have hi := orbital_overlap zeroMode hm hs hc
  simp only [Complex.conj_ofReal] at hi; rw [← hi]; unfold perpZ at hf; rw [← mul_zero (conj z),← hf,orb_inner,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he,hv] with x hx hy
  rw [hx,hy,map_mul,mul_assoc,Complex.star_def]
structure Weight where
  fn : Space → ℝ
  cont : Continuous fn
  radial : ∀ {x y}, ‖x‖ = ‖y‖ → fn y = fn x
  bound : ∃ M, ∀ x, ‖fn x‖ ≤ M

namespace Weight
variable (W : Weight)
def energy (v : Orb) := ∫ x, W.fn x * ‖v x‖^2
theorem int (v : Orb) : Integrable (fun x => W.fn x * ‖v x‖^2) := by
  obtain ⟨M,h⟩ := W.bound
  have hi := (Lp.memLp v).norm.integrable_sq
  refine (hi.const_mul M).mono' (W.cont.aestronglyMeasurable.mul hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)
theorem mem (v : Orb) : MemLp (fun x => (W.fn x:ℂ)*v x) 2 := by
  obtain ⟨M,h⟩ := W.bound
  refine ((Lp.memLp v).norm.const_mul M).mono' ((Complex.continuous_ofReal.comp W.cont).aestronglyMeasurable.mul
      (Lp.memLp v).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul,Complex.norm_real]; exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
def action (v : Orb) : Orb := (W.mem v).toLp _
theorem ae (v : Orb) : ∀ᵐ x, W.action v x = (W.fn x:ℂ)*v x := (W.mem v).coeFn_toLp
theorem herm (a b : Orb) : ⟪a,W.action b⟫_ℂ = ⟪W.action a,b⟫_ℂ := by
  rw [orb_inner,orb_inner]
  apply integral_congr_ae
  filter_upwards [W.ae a,W.ae b] with x ha hb
  rw [ha,hb,star_mul',show star (W.fn x:ℂ) = (W.fn x:ℂ) from Complex.conj_ofReal _];ring
theorem low {a : Orb} (ha : radialOrb a) : radialOrb (W.action a) := by
  apply radial_invariant
  intro U
  filter_upwards [W.ae a,U.measurePreserving.quasiMeasurePreserving.ae (W.ae a),ha.invariant U] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,W.radial (U.norm_map x).symm]
theorem high {a : Orb} (ha : a ∈ radialSpaceᗮ) : W.action a ∈ radialSpaceᗮ := by
  refine (Submodule.mem_orthogonal _ _).mpr fun b hb => ?_
  rw [W.herm]; exact (Submodule.mem_orthogonal _ _).mp ha _ (W.low hb)
theorem diag (v : Orb) : ⟪v,W.action v⟫_ℂ = (W.energy v:ℂ) := by
  rw [orb_inner,energy,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [W.ae v] with x hx
  rw [hx,mul_left_comm,Complex.star_def,Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow]
theorem split {a b : Orb} (ha : radialOrb a) (hb : b ∈ radialSpaceᗮ) : W.energy (a+b) = W.energy a + W.energy b := by
  have he : W.action (a+b) = W.action a + W.action b := by
    apply Lp.ext
    filter_upwards [W.ae (a+b),W.ae a,W.ae b,Lp.coeFn_add a b, Lp.coeFn_add (W.action a) (W.action b)] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₅,Pi.add_apply,h₂,h₃,h₄,mul_add]
  have hz : ⟪a,W.action b⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp (W.high hb) _ ha
  have hx : ⟪b,W.action a⟫_ℂ = 0 := inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hb _ (W.low ha))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← W.diag,← W.diag,← W.diag,he,inner_add_left, inner_add_right,inner_add_right,hz,hx,add_zero,zero_add]
theorem lift (v : Rad) (e : Space) (he : ‖e‖ = 1) : W.energy (liftRad v) = ∫ r, W.fn (r • e) * ‖v r‖^2 ∂dr := by
  rw [← lift_weight v (fun r => W.fn (r • e))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp only; rw [W.radial (show ‖‖x‖ • e‖ = ‖x‖ by simp [norm_smul,he])]
theorem inv (h : ∃ m > 0, ∀ x, m ≤ W.fn x) : ∃ B : Weight, ∀ x, B.fn x = (W.fn x)⁻¹ := by
  obtain ⟨m,hm,hu⟩ := h
  refine ⟨⟨fun x => (W.fn x)⁻¹,W.cont.inv₀ (fun x => (hm.trans_le (hu x)).ne'),
    fun he => congrArg Inv.inv (W.radial he),m⁻¹,fun x => ?_⟩,fun _ => rfl⟩
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hm.le.trans (hu x)))]; exact inv_anti₀ hm (hu x)
theorem gain (B : Weight) (hB : ∀ x, B.fn x = (W.fn x)⁻¹) (v : Orb) : 2 * (⟪v,B.action v⟫_ℂ).re - W.energy (B.action v) = B.energy v := by
  have he : W.energy (B.action v) = B.energy v := by
    apply integral_congr_ae
    filter_upwards [B.ae v] with x hx
    rw [hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,hB]
    by_cases h : W.fn x = 0
    · simp [h]
    field_simp
  rw [he,B.diag,Complex.ofReal_re]; ring

end Weight
def screened {u : H1} {φ : Wave} (h : CoreBound 3 u φ) (c : ℝ) : Weight where
  fn x := liA φ x+c
  cont := (screen_cont h).add continuous_const
  radial := fun he => congrArg (· + c) (LiScreen.radial h he)
  bound := ⟨5+‖c‖,fun x => (norm_add_le _ _).trans (add_le_add (by
    rw [Real.norm_of_nonneg ((half_pos (A_pos h).1).le.trans ((A_pos h).2 x))]; exact screen_le h x) le_rfl)⟩
theorem screened_pos {u : H1} {φ : Wave} (h : CoreBound 3 u φ) {c : ℝ} (hc : 0 ≤ c) : ∃ m > 0, ∀ x, m ≤ (screened h c).fn x :=
  ⟨_,half_pos (A_pos h).1,fun x => ((A_pos h).2 x).trans (le_add_of_nonneg_right hc)⟩
theorem screened_eq {u : H1} {φ : Wave} (h : CoreBound 3 u φ) (c : ℝ) (v : Orb) : (screened h c).energy v = (∫ x, liA φ x*‖v x‖^2) + c*‖v‖^2 := by
  have hi : Integrable (fun x => liA φ x * ‖v x‖^2) := by simpa only [screened,add_zero] using (screened h 0).int v
  simp only [Weight.energy,screened,add_mul,integral_add hi ((Lp.memLp v).norm.integrable_sq.const_mul c), integral_const_mul,← lp_norm_sq]
theorem weight_eq (v : Rad) : liWeight (liftRad v) = ∫ x, LiModes.loss true x * ‖v x‖^2 ∂dr := by
  have hi : Integrable (fun x => ‖liftRad v x‖^2/(1+‖x‖)^4) := by
    have hm := (Lp.memLp (liftRad v)).norm.integrable_sq
    refine hm.mono_nonneg (show AEStronglyMeasurable (fun x => ‖liftRad v x‖^2/(1+‖x‖)^4) volume by
      have := (Lp.stronglyMeasurable (liftRad v)).measurable
      apply Measurable.aestronglyMeasurable; fun_prop)
      (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun x => ?_)
    exact div_le_self (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have h := LiSTO.A_int (liftRad v)
  have hv := (Lp.memLp (liftRad v)).norm.integrable_sq
  have hj : Integrable (fun x => 3/125*(LiSTO.envelope x * ‖liftRad v x‖^2) + 125/3*(‖liftRad v x‖^2/(1+‖x‖)^4)) :=
    (h.const_mul (3/125)).add (hi.const_mul (125/3))
  rw [← lift_weight v (LiModes.loss true),liWeight,lp_norm_sq,LiSTO.A,LiSTO.inverseMoment,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul (125/3 : ℝ),
    ← integral_add (h.const_mul _) (hi.const_mul _),← integral_const_mul, ← integral_add (hv.const_mul _) (hj.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [LiModes.loss,↓reduceIte,LiSTO.envelope];ring
theorem inner_lift {f : OrbH} {g : Space → ℂ} (hv : (v1 f : Space → ℂ) =ᵐ[volume] g) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (a : Rad) :
    ⟪v1 f,liftRad a⟫_ℂ = ∫ r, star ((profile zeroMode hs hc).val r)*a r ∂dr := by
  have he := orbital_overlap zeroMode (lift_mem a) hs hc
  rw [← inner_conj_symm,orb_inner]
  have h : (∫ x, star (liftRad a x)*v1 f x) = ∫ r, conj (a r)*(profile zeroMode hs hc).val r ∂dr := by
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [lift_ae a,hv] with x hx hy
    rw [hx,hy]; rfl
  rw [h,← integral_conj]; simp only [map_mul,starRingEnd_self_apply,Complex.star_def,mul_comm]
def offset : ℝ := 21557/100000 - 2/5
def correction (p : ℝ → ℂ) (r : ℝ) := (offset*r^2 - 2*r)*‖p r‖^2
def bare (rad : Bool) (w : Profile) (x : ℝ) := ‖deriv w x‖^2 / 2 - LiModes.potential rad x * ‖w x‖^2
def ray (rad : Bool) (w : Profile) := ∫ x, bare rad w x ∂dr
theorem correction_int {p : ℝ → ℂ} (hp : Continuous p) (hc : HasCompactSupport p) : Integrable (correction p) dr := by
  refine Continuous.integrable_of_hasCompactSupport (by unfold correction; fun_prop) ?_
  exact HasCompactSupport.intro hc.isCompact fun x hx => by simp [correction,image_eq_zero_of_notMem_tsupport hx]
theorem bare_eq (rad : Bool) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    let w := fun r : ℝ => r • p r
    Integrable (bare rad w) dr ∧ ray rad w = radialForm (if rad then 0 else 1) w + ∫ r, correction p r ∂dr := by
  intro w
  let W : RadialTestComplex := ⟨w,contDiff_id.smul hp,hc.smul_left (f := id),by simp [w]⟩
  let l : ℕ := if rad then 0 else 1
  let F (x : ℝ) := ‖deriv w x‖^2/2+hydrogenPotential l x*‖w x‖^2
  have hi : Integrable F dr := hydrogenDensityComplex_integrableOn l W
  have hj := correction_int hp.continuous hc
  have he : bare rad w =ᵐ[dr] fun x => F x+correction p x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    change 0 < x at hx
    simp only [bare,F,correction,hydrogenPotential,LiModes.potential,w,norm_smul,mul_pow, Real.norm_eq_abs,sq_abs,offset]
    cases rad <;> norm_num [l] <;> field_simp <;> ring
  exact ⟨(hi.add hj).congr he.symm,(integral_congr_ae he).trans (integral_add hi hj)⟩
theorem ray_weight (W : Weight) (e : Space) {v : Profile} (hv : MemLp v 2 dr) : Integrable (fun x => W.fn (x • e)*‖v x‖^2) dr := by
  obtain ⟨M,h⟩ := W.bound
  have hi := hv.norm.integrable_sq
  refine (hi.const_mul M).mono' (((W.cont.comp (continuous_id.smul continuous_const)).aestronglyMeasurable).mul
      hi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)
theorem loss_int (rad : Bool) (v : Rad) : Integrable (fun x => LiModes.loss rad x * ‖v x‖^2) dr := by
  have hi := (Lp.memLp v).norm.integrable_sq
  have hm : Measurable (LiModes.loss rad) := by
    unfold LiModes.loss
    cases rad <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  refine hi.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  change 0 < x at hx; rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  apply mul_le_of_le_one_left (sq_nonneg _)
  unfold LiModes.loss
  split
  · rw [Real.norm_of_nonneg (by positivity)]
    have h₁ : 125/3/(1+x)^4 ≤ 125/3 := div_le_self (by norm_num) (one_le_pow₀ (by linarith))
    linarith only [h₁,min_le_left (180:ℝ) (43/10+11/4*x^2)]
  norm_num
def payment (A : ℝ → ℝ) (rad : Bool) (w : Profile) (a b : Rad) (x : ℝ) :=
  2*(star (w x)*(a x+b x)).re - A x*(‖a x‖^2+‖b x‖^2) - LiModes.loss rad x * ‖b x‖^2

theorem payment_int {u : H1} {φ : Wave} (h : CoreBound 3 u φ) (e : Space) (rad : Bool) {w : Profile} (hw : MemLp w 2 dr) (a b : Rad) :
    let A := fun x : ℝ => liA φ (x • e)
    let P := payment A rad w a b
    Integrable P dr ∧ (∫ x, P x ∂dr) = 2*((∫ x, star (w x)*a x ∂dr).re + (∫ x, star (w x)*b x ∂dr).re) -
      ((∫ x, A x*‖a x‖^2 ∂dr)+(∫ x, A x*‖b x‖^2 ∂dr)) - (∫ x, LiModes.loss rad x*‖b x‖^2 ∂dr) := by
  intro A P
  have hi (v : Rad) : Integrable (fun x => A x * ‖v x‖^2) dr := by simpa only [screened,add_zero] using ray_weight (screened h 0) e (Lp.memLp v)
  have ha := OAI.Coulomb.integrable_star_mul hw (Lp.memLp a)
  have hb := OAI.Coulomb.integrable_star_mul hw (Lp.memLp b)
  have he : P = fun x =>
      2*((star (w x)*a x).re+(star (w x)*b x).re) - (A x*‖a x‖^2 + A x*‖b x‖^2) - LiModes.loss rad x*‖b x‖^2 := by
    funext x; simp only [P,payment,mul_add,Complex.add_re]
  have hj : Integrable (fun x => 2*((star (w x)*a x).re+(star (w x)*b x).re)) dr := (ha.re.add hb.re).const_mul _
  have hk : Integrable (fun x => A x*‖a x‖^2+A x*‖b x‖^2) dr := (hi _).add (hi _)
  have ht := loss_int rad b
  rw [he]
  refine ⟨(hj.sub hk).sub ht,?_⟩
  have hh : Integrable (fun x => 2*((star (w x)*a x).re+(star (w x)*b x).re) - (A x*‖a x‖^2+A x*‖b x‖^2)) dr := hj.sub hk
  rw [integral_sub hh ht,integral_sub hj hk,integral_add (hi a) (hi b),integral_const_mul,
    integral_add (show Integrable (fun x => (star (w x)*a x).re) dr from ha.re) (show Integrable (fun x => (star (w x)*b x).re) dr from hb.re)]
  exact congrArg (fun t => 2*t-((∫ x, A x*‖a x‖^2 ∂dr)+(∫ x, A x*‖b x‖^2 ∂dr)) -
    (∫ x, LiModes.loss rad x*‖b x‖^2 ∂dr)) (congrArg₂ (·+·) (integral_re ha) (integral_re hb))
theorem mode_eq {u : H1} {φ : Wave} (h : CoreBound 3 u φ) (e : Space)
    (rad : Bool) {w : Profile} (hw : MemLp w 2 dr) (hi : Integrable (bare rad w) dr)
    (a b : Rad) :
    let A := fun x : ℝ => liA φ (x • e)
    mode A rad w a b = ray rad w + (∫ x, payment A rad w a b x ∂dr) - (if rad then LiMesh.Xcost b +
        2*‖∫ x, (ground x:ℂ)*(a x+b x) ∂dr‖^2 else 0) := by
  intro A; rw [mode,ray,← integral_add hi (payment_int h e rad hw a b).1]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold bare payment A; ring
def work (φ : Wave) (f a b : Orb) := 2*(⟪f,a+b⟫_ℂ).re - (∫ x, liA φ x*‖a x‖^2) - (∫ x, liA φ x*‖b x‖^2)

theorem low_mode {u : H1} {φ : Wave} (h : CoreBound 3 u φ) (e : Space) (he : ‖e‖ = 1)
    {f : OrbH} {g : Space → ℂ} (hf : perpZ 3 (v1 f)) (hs : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hv : (v1 f : Space → ℂ) =ᵐ[volume] g) : ∃ a b : Orb, radialOrb a ∧ radialOrb b ∧
      0 ≤ ray true (profile zeroMode hs hc).val + work φ (v1 f) a b - pExchange b - liWeight b - 2*‖⟪hyd1s 3,a+b⟫_ℂ‖^2 := by
  let w := profile zeroMode hs hc
  have hw := w.property.1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := dr) w.property.2.1
  obtain ⟨a,b,hab⟩ := li_mode_duals h e he true w.val (allowed_profile hf hs hc hv)
  refine ⟨liftRad a,liftRad b,lift_radial a,lift_radial b,?_⟩
  have hi : Integrable (bare true w.val) dr := (bare_eq true (amp_smooth zeroMode hs) (amp_compact zeroMode hc)).1
  have hA (v : Rad) : (∫ x, liA φ x*‖liftRad v x‖^2) = ∫ x, liA φ (x • e)*‖v x‖^2 ∂dr := by
    simpa only [screened,Weight.energy,add_zero] using (screened h 0).lift v e he
  rw [mode_eq h e true hw hi,(payment_int h e true hw a b).2,ite_eq_left rfl] at hab
  rw [work,hA,hA,exchange_lift,weight_eq,hyd_pair,inner_add_right,Complex.add_re, inner_lift hv hs hc,inner_lift hv hs hc]; unfold w at hab
  linarith only [hab]
theorem gain_bound {d : ℝ} (hd : 0 < d) (x y : ℂ) : 2*(star x*y).re - d*‖y‖^2 ≤ d⁻¹*‖x‖^2 := by
  have h := Complex.re_le_norm (star x*y)
  rw [norm_mul,norm_star] at h; rw [inv_mul_eq_div,le_div_iff₀ hd]; linarith only [mul_le_mul_of_nonneg_left h hd.le,sq_nonneg (‖x‖-d*‖y‖)]
def reward (e : Space) (B : Weight) (w : Profile) (x : ℝ) := B.fn (x • e)*‖w x‖^2

theorem high_mode {u : H1} {φ : Wave} (h : CoreBound 3 u φ) (e : Space) (he : ‖e‖ = 1) (B C : Weight) (hb : ∀ x, B.fn x = ((screened h 0).fn x)⁻¹)
    (hc : ∀ x, C.fn x = ((screened h (225/1000)).fn x)⁻¹)
    {p : ℝ → ℂ} (hs : ContDiff ℝ ∞ p) (ht : HasCompactSupport p) :
    let w := fun r : ℝ => r • p r
    0 ≤ ray false w + (∫ x, reward e B w x ∂dr) + ∫ x, reward e C w x ∂dr := by
  intro w
  have hw : allowed false w := ⟨contDiff_id.smul hs,ht.smul_left (f := id),by simp [w],by simp⟩
  obtain ⟨a,b,ha⟩ := li_mode_duals h e he false w hw
  have hm := hw.1.continuous.memLp_of_hasCompactSupport (μ := dr) (p := 2) hw.2.1
  have hi := (bare_eq false hs ht).1
  rw [mode_eq h e false hm hi,ite_eq_right (by decide),sub_zero] at ha
  rw [add_assoc,← integral_add (show Integrable (reward e B w) dr from ray_weight B e hm)
    (show Integrable (reward e C w) dr from ray_weight C e hm)]
  refine ha.trans (add_le_add le_rfl (integral_mono (payment_int h e false hm a b).1 ((ray_weight B e hm).add (ray_weight C e hm)) ?_))
  intro x
  have hp := (half_pos (A_pos h).1).trans_le ((A_pos h).2 (x • e))
  simp only [payment,reward,hb,hc,screened,add_zero,LiModes.loss,Bool.false_eq_true,↓reduceIte, mul_add,Complex.add_re]
  linarith only [gain_bound hp (w x) (a x), gain_bound (add_pos hp (by norm_num : (0:ℝ) < 225/1000)) (w x) (b x)]
variable {g : Space → ℂ}
theorem correction_prod (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun z : Sphere × ℝ => correction (high 1 g z.1) z.2) product :=
  high_integrable 1 hs hc (G := fun r a _ => (offset*r^2 - 2*r)*‖a‖^2) (by fun_prop) (by simp)
theorem correction_eq (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : offset*(∫ x, ‖g x‖^2) - 2*(∫ x, HydrogenAngular.potential g x) =
      (∫ r, correction (amp zeroMode g) r ∂dr) + ∫ s : Sphere, ∫ r, correction (high 1 g s) r ∂dr ∂surface := by
  have hi := (hs.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).norm.integrable_sq
  have hj := potential_integrable hs.continuous hc
  have hk := correction_prod hs hc
  have hl := correction_int (amp_smooth zeroMode hs).continuous (amp_compact zeroMode hc)
  rw [polar_integral hi,polar_integral hj,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((polar_integrable hi).const_mul _) ((polar_integrable hj).const_mul _),
    ← integral_prod _ hk,integral_prod_symm _ hk,← integral_add hl hk.integral_prod_right]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  have hm := mass_split 1 (slice_cont hs.continuous r)
  rw [below_one,Finset.sum_singleton] at hm; rw [potential_sphere hr,smul_eq_mul]
  change offset*(r^2*mass (slice g r)) - 2*(r*mass (slice g r)) = _; rw [hm]; simp only [correction,HydrogenAngular.amp,high,integral_const_mul]
  unfold mass; ring

theorem ray_int (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : Integrable (fun s => ray false (tailProfile 1 hs hc s).val) surface := by
  have h (s : Sphere) : ray false (tailProfile 1 hs hc s).val = (∫ x, rayCost 1 (high 1 g s) x ∂dr) + ∫ r, correction (high 1 g s) r ∂dr := by
    rw [rayCost_form 1 (high_smooth 1 hs s) (high_compact 1 s hc)]; exact (bare_eq false (high_smooth 1 hs s) (high_compact 1 s hc)).2
  simp_rw [h]
  exact (high_cost_integrable 1 hs hc).integral_prod_left.add (correction_prod hs hc).integral_prod_left

theorem base_lower {f : OrbH} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hv : (v1 f : Space → ℂ) =ᵐ[volume] g) :
    ray true (profile zeroMode hs hc).val + (∫ s, ray false (tailProfile 1 hs hc s).val ∂surface) ≤ base f := by
  have h (s : Sphere) : ray false (tailProfile 1 hs hc s).val = radialForm 1 (tailProfile 1 hs hc s).val + ∫ r, correction (high 1 g s) r ∂dr :=
    (bare_eq false (high_smooth 1 hs s) (high_compact 1 s hc)).2
  have hi : Integrable (fun s => radialForm 1 (tailProfile 1 hs hc s).val) surface := by
    have e (s : Sphere) : (∫ r, rayCost 1 (high 1 g s) r ∂dr) = radialForm 1 (tailProfile 1 hs hc s).val := by
      rw [rayCost_form 1 (high_smooth 1 hs s) (high_compact 1 s hc)]
      rfl
    simp_rw [← e]
    exact (high_cost_integrable 1 hs hc).integral_prod_left
  have ht : ray true (profile zeroMode hs hc).val = radialForm 0 (profile zeroMode hs hc).val + ∫ r, correction (amp zeroMode g) r ∂dr :=
    (bare_eq true (amp_smooth zeroMode hs) (amp_compact zeroMode hc)).2
  have hm : ‖v1 f‖^2 = ∫ x, ‖g x‖^2 := by
    rw [lp_norm_sq]; exact integral_congr_ae (hv.mono fun _ e => by simp only [e])
  have hn : nuc1 (v1 f) = ∫ x, HydrogenAngular.potential g x := integral_congr_ae (hv.mono fun _ e => by simp only [HydrogenAngular.potential,e])
  have hf : base f = HydrogenAngular.form g + (offset*(∫ x, ‖g x‖^2) - 2*(∫ x, HydrogenAngular.potential g x)) := by
    rw [base,h1Z,orb_grad_smooth hs hc hv,hm,hn,form_eq hs hc]; unfold offset HydrogenAngular.potential; ring
  simp_rw [h]
  rw [integral_add hi (correction_prod hs hc).integral_prod_left,ht,hf,correction_eq hs hc]; linarith only [(li_mode_decomposition hs hc).2.2]
theorem reward_prod (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (W : Weight) (e : Space) :
    Integrable (fun z : Sphere × ℝ => reward e W (tailProfile 1 hs hc z.1).val z.2) product :=
  high_integrable 1 hs hc (G := fun r a _ => W.fn (r • e)*‖r • a‖^2) (by have := W.cont; fun_prop) (by simp)
theorem reward_eq {f : OrbH} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hv : (v1 f : Space → ℂ) =ᵐ[volume] g) (W : Weight) (e : Space) (he : ‖e‖ = 1) : W.energy (highPart (v1 f)) =
      ∫ s, ∫ r, reward e W (tailProfile 1 hs hc s).val r ∂dr ∂surface := by
  have h := (li_lowPart_smooth hs hc hv).2
  have hm : (fun x => W.fn x*‖highPart (v1 f) x‖^2) =ᵐ[volume] fun x => W.fn x*‖remainder 1 g x‖^2 := h.mono fun _ hx => by simp only [hx]
  rw [Weight.energy,integral_congr_ae hm,(polar_data _).2,← integral_prod _ (reward_prod hs hc W e)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))] with z hz
  change 0 < z.2 at hz
  have he' : ‖z.2 • e‖ = ‖z.2 • z.1.val‖ := by simp [norm_smul,he]
  simp only [pull,smul_eq_mul,remainder_ray _ _ hz,reward,tailProfile,W.radial he',norm_smul, Real.norm_eq_abs,mul_pow,sq_abs]; ring
attribute [local irreducible] h1Z LiSTO.form liWeight pExchange
theorem screened_split {u : H1} {φ : Wave} (h : CoreBound 3 u φ) {a c : Orb} (ha : radialOrb a) (hc : c ∈ radialSpaceᗮ) :
    (∫ x, liA φ x*‖(a+c : Orb) x‖^2) = (∫ x, liA φ x*‖a x‖^2) + ∫ x, liA φ x*‖c x‖^2 := by
  simpa only [screened_eq,zero_mul,add_zero] using (screened h 0).split ha hc
theorem join {u : H1} {φ : Wave} (h : CoreBound 3 u φ) (f : OrbH) {a b c d : Orb} (ha : radialOrb a) (hb : radialOrb b)
    (hc : c ∈ radialSpaceᗮ) (hd : d ∈ radialSpaceᗮ) : base f + work φ (v1 f) a b - pExchange b - liWeight b -
      2*‖⟪hyd1s 3,a+b⟫_ℂ‖^2 + work φ (highPart (v1 f)) c d - 225/1000*‖d‖^2 ≤ dual φ f (a+c) (b+d) := by
  have hz : c+d ∈ radialSpaceᗮ := (radialSpaceᗮ).add_mem hc hd
  have h₁ : ⟪hyd1s 3,c+d⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hz _ hyd_radial
  have h₂ : ⟪highPart (v1 f),c+d⟫_ℂ = ⟪v1 f,c+d⟫_ℂ := by
    change ⟪v1 f-lowPart (v1 f),c+d⟫_ℂ = _; rw [inner_sub_left,(Submodule.mem_orthogonal _ _).mp hz _ (li_spherical_split _).2.1,sub_zero]
  have h₃ := (abs_le.mp (li_exchange_error u φ h b).2).2
  have h₄ := (abs_le.mp (li_exchange_error u φ h d).1).2
  have h₅ := (abs_le.mp (nonradial d hd)).2
  unfold modelError at h₃ h₄
  rw [dual,screened_split h ha hc,screened_split h hb hd,exchange_orthogonal h hb hd,
    add_add_add_comm a c b d,inner_add_right (hyd1s 3) (a+b) (c+d),h₁,add_zero, inner_add_right (v1 f),Complex.add_re,work,work,h₂,base]
  linarith only [h₃,h₄,h₅]

theorem smooth_duals {u : H1} {φ : Wave} (h : CoreBound 3 u φ) (f : OrbH) (hf : f ∈ OrbApprox.tests) (hp : perpZ 3 (v1 f)) :
    ∃ a b : Orb, 0 ≤ dual φ f a b := by
  obtain ⟨g,hs,hc,hv⟩ := hf
  let e : Space := PiLp.single 2 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨a,b,ha,hb,hl⟩ := low_mode h e he hp hs hc hv
  obtain ⟨B,hB⟩ := (screened h 0).inv (screened_pos h le_rfl)
  obtain ⟨C,hC⟩ := (screened h (225/1000)).inv (screened_pos h (by norm_num))
  let v := highPart (v1 f)
  have hv' : v ∈ radialSpaceᗮ := (li_spherical_split (v1 f)).2.2
  have hh : 0 ≤ (∫ s, ray false (tailProfile 1 hs hc s).val ∂surface) + B.energy v + C.energy v := by
    have hi := (reward_prod hs hc B e).integral_prod_left
    have hj := (reward_prod hs hc C e).integral_prod_left
    have h₁ := ray_int hs hc
    have hsum : Integrable (fun s => ray false (tailProfile 1 hs hc s).val +
        ∫ x, reward e B (tailProfile 1 hs hc s).val x ∂dr) surface := h₁.add hi
    unfold v
    rw [reward_eq hs hc hv B e he,reward_eq hs hc hv C e he, ← integral_add h₁ hi,← integral_add hsum hj]
    exact integral_nonneg fun s => high_mode h e he B C hB hC (high_smooth 1 hs s) (high_compact 1 s hc)
  have hw : work φ v (B.action v) (C.action v) - 225/1000*‖C.action v‖^2 = B.energy v + C.energy v := by
    have h₁ := (screened h 0).gain B hB v
    have h₂ := (screened h (225/1000)).gain C hC v
    rw [screened_eq,zero_mul,add_zero] at h₁; rw [screened_eq] at h₂; rw [work,inner_add_right,Complex.add_re]; linarith only [h₁,h₂]
  refine ⟨_,_,le_trans ?_ (join h f ha hb (B.high hv') (C.high hv'))⟩
  rw [add_sub_assoc,hw]; linarith only [base_lower hs hc hv,hh,hl]

end LiAngular

theorem li_duals (u : H1) (φ : Wave) (h : CoreBound 3 u φ) (f : OrbH) (hf : perpZ 3 (v1 f)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : Orb, -ε ≤ dual φ f a b := LiAngular.dual_density h (LiAngular.smooth_duals h) f hf ε hε

theorem li_nonradial_kernel (v : Orb) : ‖highPart v‖^2 + ‖lowPart v‖^2 = ‖v‖^2 ∧ radialOrb (lowPart v) ∧
      |pExchange (highPart v)| ≤ 1/5 * ‖highPart v‖^2 := ⟨(li_spherical_split v).1,(li_spherical_split v).2.1,
    LiAngular.nonradial _ (li_spherical_split v).2.2⟩
end

end AtomicIonization.Unconditional
