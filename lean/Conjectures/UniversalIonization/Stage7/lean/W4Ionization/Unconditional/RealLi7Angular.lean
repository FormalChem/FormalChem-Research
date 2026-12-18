import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Modes
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Squares
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Rotation
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearRotationHaar

namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 800000

namespace LiAngular
theorem dense_perp (f : OrbH) (hf : perpZ 3 (v1 f)) : ∃ u : ℕ → OrbH, Tendsto u atTop (𝓝 f) ∧
      ∀ n, u n ∈ OrbApprox.tests ∧ perpZ 3 (v1 (u n)) := by
  have hv : Continuous v1 := (weakGraphValue spaceDirections).continuous
  have hc : Continuous (fun g => ⟪hyd1s 3,v1 g⟫_ℂ) := continuous_const.inner hv
  have hz : (0:ℝ) < 3 := by norm_num
  obtain ⟨w,hw,ht⟩ := orb_smooth_dense (OrbGround.state hz)
  have he := (hc.tendsto _).comp hw
  rw [OrbGround.state_val,he_inner_one (hyd1s_norm_sq hz)] at he
  obtain ⟨i,hi⟩ := (he.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))).exists
  change ⟪hyd1s 3,v1 (w i)⟫_ℂ ≠ 0 at hi
  obtain ⟨b,hs,hb,hk⟩ := ht i
  obtain ⟨u,hu,hu'⟩ := orb_smooth_dense f
  let z (n) := ⟪hyd1s 3,v1 (u n)⟫_ℂ / ⟪hyd1s 3,v1 (w i)⟫_ℂ
  have h0 : Tendsto z atTop (𝓝 0) := by
    unfold perpZ at hf
    simpa only [hf,zero_div,Function.comp_apply,z] using ((hc.tendsto _).comp hu).div_const ⟪hyd1s 3,v1 (w i)⟫_ℂ
  refine ⟨fun n => u n - z n • w i, ?_,fun n => ⟨?_,?_⟩⟩
  · simpa only [zero_smul,sub_zero] using hu.sub (h0.smul (tendsto_const_nhds (x := w i)))
  · obtain ⟨g,hg,hg',he'⟩ := hu' n
    refine ⟨fun x => g x - z n * b x,hg.sub (contDiff_const.mul hs),hg'.sub hb.mul_left,?_⟩
    filter_upwards [hk,he',Lp.coeFn_sub (v1 (u n)) (z n • v1 (w i)), Lp.coeFn_smul (z n) (v1 (w i))] with x h1 h2 h3 h4
    refine h3.trans ?_
    simp only [Pi.sub_apply,h2,h4,Pi.smul_apply,h1,smul_eq_mul]
  change ⟪hyd1s 3,v1 (u n) - z n • v1 (w i)⟫_ℂ = 0; rw [inner_sub_right,inner_smul_right,div_mul_cancel₀ _ hi,sub_self]
theorem continuous_addUp (u : H1) : Continuous (addUp u) := by
  let J : OrbH →ₗ[ℂ] TriH :=
    { toFun := addUp u
      map_add' := fun f g => by
        apply v3_injective
        rw [v3_add,addUp_val,addUp_val,addUp_val,show v1 (f+g) = v1 f + v1 g from rfl,map_add]
      map_smul' := fun z f => by
        apply v3_injective
        rw [RingHom.id_apply,v3_smul,addUp_val,addUp_val,show v1 (z • f) = z • v1 f from rfl,map_smul] }
  refine J.continuous_of_seq_closed_graph ?_
  intro g f y hg hy
  have hv : Continuous v3 := (weakGraphValue (sectorDirections 3)).continuous
  have hf : Continuous v1 := (weakGraphValue spaceDirections).continuous
  apply v3_injective
  change v3 y = v3 (addUp u f); rw [addUp_val]
  have h := (hv.tendsto _).comp hy
  change Tendsto (fun n => v3 (addUp u (g n))) atTop (𝓝 (v3 y)) at h; simp only [addUp_val] at h
  exact tendsto_nhds_unique h (((createL u).continuous.comp hf).tendsto _ |>.comp hg)
def base (f : OrbH) := h1Z 3 f + (21557/100000 - 2/5) * ‖v1 f‖^2
def ceiling (u : H1) (f : OrbH) := qZ 3 (addUp u f) + (E 3 2 + 14991/2000) * ‖v3 (addUp u f)‖^2
attribute [local irreducible] h1Z qZ E addUp liA LiSTO.form
private theorem dual_affine (φ : Wave) (f g : OrbH) (a b : Orb) (t : ℝ) :
    let y := g + (t:ℂ) • (g - f)
    dual φ y a b - base y = (1+t)*(dual φ g a b - base g) - t*(dual φ f a b - base f) := by
  intro y
  have hy : v1 y = v1 g + (t:ℂ) • (v1 g - v1 f) := rfl
  simp only [dual,base,hy,inner_add_left,inner_smul_left,inner_sub_left,Complex.conj_ofReal, Complex.add_re,Complex.re_ofReal_mul,Complex.sub_re]
  ring

/-- Extrapolate from the target to the smooth approximants. The upper bound from
the three-body form controls all dual fields simultaneously. -/
theorem dual_density {u : H1} {φ : Wave} (h : CoreBound 3 u φ) (smooth : ∀ g ∈ OrbApprox.tests, perpZ 3 (v1 g) → ∃ a b : Orb, 0 ≤ dual φ g a b)
    (f : OrbH) (hf : perpZ 3 (v1 f)) (ε : ℝ) (hε : 0 < ε) : ∃ a b : Orb, -ε ≤ dual φ f a b := by
  obtain ⟨g,hg,ht⟩ := dense_perp f hf
  have hv : Continuous v1 := (weakGraphValue spaceDirections).continuous
  have hv' : Continuous v3 := (weakGraphValue (sectorDirections 3)).continuous
  have hb : Continuous base := (continuous_h1Z 3).add (continuous_const.mul (hv.norm.pow 2))
  have hc : Continuous (ceiling u) := ((continuous_qZ 3).comp (continuous_addUp u)).add
    (continuous_const.mul ((hv'.comp (continuous_addUp u)).norm.pow 2))
  let t := (|ceiling u f| + 1) / ε
  have htp : 0 < t := by unfold t; positivity
  let y (n : ℕ) := g n + (t:ℂ) • (g n - f)
  have hy : Tendsto y atTop (𝓝 f) := by
    simpa only [sub_self,smul_zero,add_zero] using hg.add ((hg.sub (tendsto_const_nhds (x := f))).const_smul (t:ℂ))
  have htε : ceiling u f < t*ε := by
    rw [show t*ε = |ceiling u f| + 1 by exact div_mul_cancel₀ _ hε.ne']; linarith only [le_abs_self (ceiling u f)]
  have hl := (((hc.tendsto _).comp hy).sub ((hb.tendsto _).comp hy)).add (((hb.tendsto _).comp hg).const_mul (1+t))
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (show ceiling u f - base f + (1+t)*base f < t*ε+t*base f by linarith only [htε]))).exists
  change ceiling u (y n) - base (y n) + (1+t)*base (g n) < t*ε+t*base f at hn
  obtain ⟨a,b,hab⟩ := smooth _ (ht n).1 (ht n).2
  have hp : perpZ 3 (v1 (y n)) := by
    change ⟪hyd1s 3,v1 (g n) + (t:ℂ) • (v1 (g n) - v1 f)⟫_ℂ = 0
    rw [inner_add_right,inner_smul_right,inner_sub_right,(ht n).2,hf,sub_zero,mul_zero,add_zero]
  have hr : remOrth 3 u 0 := by
    constructor
    · rw [swapTri_alt_iff,v3_zero,map_zero,neg_zero]
    rw [v3_zero,map_zero,map_zero]
  have hd := li_dual_reduction u φ h 0 (y n) hr hp a b
  rw [add_zero] at hd
  change dual φ (y n) a b ≤ ceiling u (y n) at hd
  refine ⟨a,b,(mul_le_mul_iff_right₀ htp).mp ?_⟩
  have ha := dual_affine φ f (g n) a b t
  change dual φ (y n) a b - base (y n) = _ at ha; linarith only [hn,hd,ha,mul_nonneg (by linarith only [htp] : 0 ≤ 1+t) hab]

end LiAngular

namespace LiAngular
open LiScreen Set Universal
def middle (r s : ℝ) := Real.sqrt (r^2+s^2)
def budget (r : ℝ) := 7/250 + 3/10*r
theorem budget_pos {r : ℝ} (hr : 0 ≤ r) : 0 < budget r := by unfold budget; positivity

/-- Squaring the distance-median bound leaves a polynomial in
sqrt(s) and sqrt(r)-sqrt(s) with positive coefficients. -/
private theorem median_poly {r s : ℝ} (hs : 0 < s) (hr : s ≤ r) : r^3+3*r*s^2-middle r s ^ 3 ≤ 6/5 * (Real.sqrt r*Real.sqrt s)^3 := by
  let A := Real.sqrt r
  let B := Real.sqrt s
  have ha : A^2 = r := Real.sq_sqrt (hs.le.trans hr)
  have hb : B^2 = s := Real.sq_sqrt hs.le
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hD : 0 ≤ A-B := sub_nonneg.mpr (Real.sqrt_le_sqrt hr)
  have he : (r^2+s^2)^3 - (r^3+3*r*s^2-6/5*(A*B)^3)^2 = B^3/25 * (4*B^9 + 24*B^8*(A-B) + 420*B^7*(A-B)^2 + 1320*B^6*(A-B)^3 +
      2520*B^5*(A-B)^4 + 3324*B^4*(A-B)^5 + 2904*B^3*(A-B)^6 + 1560*B^2*(A-B)^7 + 465*B*(A-B)^8 + 60*(A-B)^9) := by
    rw [← ha,← hb]; ring
  rw [sub_le_comm]
  apply le_of_sq_le_sq _ (by unfold middle; positivity)
  rw [← pow_mul,mul_comm 3 2,pow_mul,middle,Real.sq_sqrt (by positivity)]
  refine sub_nonneg.mp ?_
  change 0 ≤ (r^2+s^2)^3 - (r^3+3*r*s^2-6/5*(A*B)^3)^2; rw [he]; positivity
private theorem dist_first {r s : ℝ} (hs : 0 < s) (hr : s ≤ r) : (∫ x in |r-s|..(r+s), x*|x-middle r s|) / (2*r*s) ≤
      2/5 * (Real.sqrt r*Real.sqrt s) := by
  let m := middle r s
  have hr' := hs.trans_le hr
  have hm : m^2 = r^2+s^2 := Real.sq_sqrt (by positivity)
  have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
  have hl : r-s ≤ m := le_of_sq_le_sq (by nlinarith) hm₀
  have hu : m ≤ r+s := le_of_sq_le_sq (by nlinarith) (by positivity)
  let f x := x*|x-m|
  have hf : Continuous f := by unfold f; fun_prop
  have hp (a b : ℝ) : (∫ x in a..b, (x^2-m*x)) = (b^3-a^3)/3-m*((b^2-a^2)/2) := by
    rw [intervalIntegral.integral_sub (f := fun x : ℝ => x^2) (g := fun x : ℝ => m*x)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul,integral_id,integral_pow]
    norm_num
  have h₁ : (∫ x in (r-s)..m, f x) = -∫ x in (r-s)..m, (x^2-m*x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hl]
    intro x hx; unfold f; rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; ring
  have h₂ : (∫ x in m..(r+s), f x) = ∫ x in m..(r+s), (x^2-m*x) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hu]
    intro x hx; unfold f; rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; ring
  have he : (Real.sqrt r*Real.sqrt s)^3 = Real.sqrt r*Real.sqrt s*(r*s) := by
    rw [pow_succ',mul_pow,Real.sq_sqrt hr'.le,Real.sq_sqrt hs.le]
  have ha := median_poly hs hr
  rw [he] at ha
  change (∫ x in |r-s|..(r+s), f x) / _ ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hr),← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (r-s) m) (hf.intervalIntegrable m (r+s)),h₁,h₂,hp,hp, div_le_iff₀ (by positivity)]
  change r^3+3*r*s^2-m^3 ≤ _ at ha; linarith only [ha,congrArg (· * m) hm]
theorem distance_mean {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : (∫ x in |r-s|..(r+s), x*|x-middle r s|) / (2*r*s) ≤
      2/5 * (Real.sqrt r*Real.sqrt s) := by
  rcases le_total s r with h|h
  · exact dist_first hs h
  rw [abs_sub_comm,add_comm r s,show middle r s = middle s r by simp [middle,add_comm], mul_right_comm (2:ℝ) r s,mul_comm (Real.sqrt r)]
  exact dist_first hr h
theorem screened_deviation (r s x : ℝ) (hx : 0 ≤ x) :
    |db x-db (middle r s)| ≤ |x-middle r s|/(1+middle r s/5) := by
  have hm : 0 ≤ middle r s := Real.sqrt_nonneg _
  have he : db x-db (middle r s) = (x-middle r s)/(1+middle r s/5)/(1+x/5) := by
    unfold db; field_simp; ring
  rw [he,abs_div,abs_div,abs_of_pos (by positivity : 0 < 1+x/5), abs_of_pos (by positivity : 0 < 1+middle r s/5)]
  exact div_le_self (by positivity) (by linarith)

theorem median_budget {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : (2/5*(Real.sqrt r*Real.sqrt s))/(1+middle r s/5) ≤
      Real.sqrt (budget r)*Real.sqrt (budget s) := by
  let q := Real.sqrt r*Real.sqrt s
  have hq : 0 ≤ q := by unfold q; positivity
  have he : q^2 = r*s := by unfold q;rw [mul_pow,Real.sq_sqrt hr.le,Real.sq_sqrt hs.le]
  have hm : 7/5*q ≤ middle r s := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),mul_pow,he]
    nlinarith only [sq_nonneg (r-s),mul_pos hr hs]
  refine le_trans (b := 7/250 + 3/10*q) ?_ ?_
  · have hn : 0 ≤ middle r s := Real.sqrt_nonneg _
    rw [div_le_iff₀ (by positivity)]
    change 2/5*q ≤ _
    nlinarith only [hm,mul_le_mul_of_nonneg_left hm hq,hq,sq_nonneg (9*q-5)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (budget_pos hr.le).le,Real.sq_sqrt (budget_pos hs.le).le]
  have hq' : 2*q ≤ r+s := le_of_sq_le_sq (by rw [mul_pow,he]; nlinarith [sq_nonneg (r-s)]) (by positivity)
  unfold budget
  nlinarith only [he,hq']
def deviation (x y : Space) :=
  |db ‖x-y‖ - db (middle ‖x‖ ‖y‖)| / (Real.sqrt (budget ‖x‖)*Real.sqrt (budget ‖y‖))
theorem dev_cont : Continuous (fun z : Space × Space => deviation z.1 z.2) := by
  have hd := db_cont (show Continuous (fun z : Space × Space => ‖z.1-z.2‖) by fun_prop) (fun _ => norm_nonneg _)
  have hm := db_cont (show Continuous (fun z : Space × Space => middle ‖z.1‖ ‖z.2‖) by
    unfold middle; fun_prop) (fun _ => Real.sqrt_nonneg _)
  refine (hd.sub hm).abs.div (by unfold budget; fun_prop) ?_
  intro z; unfold budget; positivity
theorem dev_nonneg (x y : Space) : 0 ≤ deviation x y := by unfold deviation; positivity
theorem dev_symm (x y : Space) : deviation x y = deviation y x := by
  unfold deviation middle; rw [norm_sub_rev,add_comm (‖x‖^2),mul_comm]
theorem dev_le (x y : Space) : deviation x y ≤ 200 := by
  have hm : 0 ≤ middle ‖x‖ ‖y‖ := Real.sqrt_nonneg _
  have he : |db ‖x-y‖ - db (middle ‖x‖ ‖y‖)| ≤ 5 := by
    rw [abs_le]
    constructor <;> linarith only [db_nonneg hm,db_nonneg (norm_nonneg (x-y)),db_le hm, db_le (norm_nonneg (x-y))]
  have h (z : Space) : 1/6 ≤ Real.sqrt (budget ‖z‖) := by
    rw [Real.le_sqrt (by norm_num) (budget_pos (norm_nonneg z)).le]; unfold budget; linarith only [norm_nonneg z]
  rw [deviation,div_le_iff₀ (mul_pos (by linarith [h x]) (by linarith [h y]))]
  linarith only [he,mul_le_mul (h x) (h y) (by norm_num) (Real.sqrt_nonneg _)]
theorem dev_sphere {r : ℝ} (hr : 0 < r) {y : Space} (hy : y ≠ 0) : (∫ x, deviation (r • x) y ∂sphereLaw) ≤ 1 := by
  let s := ‖y‖
  let m := middle r s
  let d := Real.sqrt (budget r)*Real.sqrt (budget s)
  have hs : 0 < s := norm_pos_iff.mpr hy
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hd : 0 < d := mul_pos (Real.sqrt_pos.mpr (budget_pos hr.le)) (Real.sqrt_pos.mpr (budget_pos hs.le))
  let f (x : Space) := |‖r • x-y‖-m|
  have hf : Integrable f sphereLaw := by
    refine (integrable_const (r+s+m)).mono' (show Continuous f by unfold f;fun_prop).aestronglyMeasurable ?_
    filter_upwards [sphereLaw_unit] with x hx
    have he := norm_sub_le (r • x) y
    rw [norm_smul,hx,Real.norm_of_nonneg hr.le,mul_one] at he; unfold f s; rw [Real.norm_eq_abs,abs_abs,abs_le]
    constructor <;> linarith only [he,norm_nonneg (r • x-y),hm,norm_nonneg y,hr]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => dev_nonneg _ _) ((hf.div_const (1+m/5)).div_const d) ?_).trans ?_
  · filter_upwards [sphereLaw_unit] with x hx
    rw [deviation,norm_smul,hx,Real.norm_of_nonneg hr.le,mul_one]; exact div_le_div_of_nonneg_right (screened_deviation _ _ _ (norm_nonneg _)) hd.le
  have he : (∫ x, f x ∂sphereLaw) = (∫ x in |r-s|..(r+s), x*|x-middle r s|)/(2*r*s) :=
    LiProjection.sphere_shell (fun t => |t-m|) (by fun_prop) hr hy
  rw [integral_div,integral_div,he,div_le_iff₀ hd,one_mul]
  exact (div_le_div_of_nonneg_right (distance_mean hr hs) (by positivity : 0 ≤ 1+m/5)).trans (median_budget hr hs)
def density (x : Space) := budget ‖x‖ * ‖LiSTO.orbital x‖^2
theorem density_nonneg (x : Space) : 0 ≤ density x := mul_nonneg (budget_pos (norm_nonneg x)).le (sq_nonneg _)
theorem density_int : Integrable density ∧ (∫ x, density x) ≤ 1/5 := by
  have h := (LiSTO.formula 1).1
  have he : density = fun x => 7/250*‖LiSTO.orbital x‖^2 + 3/10*(‖x‖^1*‖LiSTO.orbital x‖^2) := by funext x; unfold density budget; ring
  have hi := LiSTO.mem.norm.integrable_sq.const_mul (7/250)
  rw [he]
  refine ⟨hi.add (h.const_mul _),?_⟩
  rw [integral_add hi (h.const_mul _),integral_const_mul,integral_const_mul,LiSTO.mass, (LiSTO.formula 1).2]
  have h₁ : (LiSTO.moment 1:ℝ)*1000 < LiSTO.moment 0*573 := by exact_mod_cast LiSTO.moment_bounds.2.1
  have h₂ : (LiSTO.moment 1:ℝ)/LiSTO.moment 0 < 573/1000 := (div_lt_div_iff₀ LiSTO.positive (by norm_num)).mpr (by linarith)
  linarith only [h₂]
open Rotation

theorem average_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : Space → E} (hm : Measurable f) (hi : Integrable f) :
    (∫ x, f x) = ∫ x, ∫ g, f (act g x) ∂law := by
  let R (z : G × Space) := f (act z.1 z.2)
  have hh (g : G) (k : Space → ℝ) : (∫ x, k (act g x)) = ∫ x, k x :=
    (mp g).integral_comp (Unitary.linearIsometryEquiv g).toHomeomorph.measurableEmbedding k
  have hr : Integrable R (law.prod volume) := by
    refine (integrable_prod_iff (hm.comp continuous_action.measurable).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun g => (mp g).integrable_comp_of_integrable hi,?_⟩
    change Integrable (fun g : G => ∫ x, ‖f (act g x)‖) law
    simp_rw [show ∀ g : G, (∫ x, ‖f (act g x)‖) = ∫ x, ‖f x‖ from fun g => hh g (fun x => ‖f x‖)]
    exact integrable_const _
  have e (g : G) : (∫ x, R (g,x)) = ∫ x, f x := (mp g).integral_comp (Unitary.linearIsometryEquiv g).toHomeomorph.measurableEmbedding f
  change _ = ∫ x, ∫ g, R (g,x) ∂law; rw [← integral_prod_symm R hr,integral_prod R hr]; simp only [e,integral_const,probReal_univ,one_smul]
theorem dev_row {y : Space} (hy : y ≠ 0) : (∫ x, deviation x y*density x) ≤ 1/5 := by
  have hc := dev_cont.comp (show Continuous (fun x : Space => (x,y)) by fun_prop)
  simp only [Function.comp_def] at hc
  have hd : Continuous density := by
    have h := LiSTO.continuous_raw LiSTO.data
    unfold density budget LiSTO.orbital
    fun_prop
  have hi : Integrable (fun x => deviation x y*density x) := (density_int.1.const_mul 200).mono_nonneg (hc.mul hd).aestronglyMeasurable
      (ae_of_all _ fun _ => mul_nonneg (dev_nonneg _ _) (density_nonneg _))
      (ae_of_all _ fun _ => mul_le_mul_of_nonneg_right (dev_le _ _) (density_nonneg _))
  have hf : Measurable (fun x => deviation x y*density x) := hc.measurable.mul hd.measurable
  rw [average_integral hf hi]
  refine le_trans (integral_mono_of_nonneg ?_ density_int.1 ?_) density_int.2
  · exact ae_of_all _ fun _ => integral_nonneg fun _ => mul_nonneg (dev_nonneg _ _) (density_nonneg _)
  filter_upwards [volume.ae_ne (0:Space)] with x hx
  have he (g : G) : density (act g x) = density x := by simp only [density,LiSTO.orbital,norm_act]
  simp only [he,integral_mul_const]
  refine mul_le_of_le_one_left (density_nonneg _) ?_
  have h := integral_map (μ := law) (continuous_orbit x).measurable.aemeasurable hc.aestronglyMeasurable
  rw [orbit_law,hpsSphere,integral_map (by fun_prop) hc.aestronglyMeasurable] at h; simp only [zero_add] at h
  exact h.symm.trans_le (dev_sphere (norm_pos_iff.mpr hx) hy)
open HydrogenAngular
theorem zero_ne : wave zeroMode 0 ≠ 0 := by
  intro he
  have h := wave_orthonormal zeroMode zeroMode
  simp [wave_zero,he] at h
theorem radial_norm {f : Space → ℂ} {v : Orb} (hv : (v : Space → ℂ) =ᵐ[volume] f) (hf : ∀ x y : Space, ‖x‖ = ‖y‖ → f x = f y) : radialOrb v := by
  let e : Space := PiLp.single 2 0 1
  have he : ‖e‖ = 1 := by simp [e]
  refine radial_of_test ⟨fun t => (t:ℂ)*f (t • e)/wave zeroMode 0,?_⟩
  filter_upwards [hv,volume.ae_ne (0:Space)] with x hx hn
  have h : ‖‖x‖ • e‖ = ‖x‖ := by simp [norm_smul,he]
  rw [hx,orbital,hf _ _ h]; simp only [wave_zero]
  have h₁ : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  have h₂ := zero_ne
  field_simp
theorem radial_invariant {v : Orb} (h : ∀ U : Space ≃ₗᵢ[ℝ] Space, ∀ᵐ x : Space, v (U x) = v x) : radialOrb v := by
  have hm := (Lp.stronglyMeasurable v).measurable
  have ha : ∀ᵐ x : Space, ∀ᵐ g ∂law, v (act g x) = v x := (Measure.ae_ae_comm (p := fun g x => v (act g x) = v x)
      (measurableSet_eq_fun (hm.comp continuous_action.measurable) (hm.comp measurable_snd))).mp
      (ae_of_all _ fun g => h (Unitary.linearIsometryEquiv g))
  refine radial_norm (f := fun x => ∫ g, v (act g x) ∂law) ?_ ?_
  · filter_upwards [ha] with x hx
    rw [integral_congr_ae hx,integral_const,probReal_univ,one_smul]
  intro x y he
  rw [← integral_map (continuous_orbit x).measurable.aemeasurable hm.aestronglyMeasurable,
    ← integral_map (continuous_orbit y).measurable.aemeasurable hm.aestronglyMeasurable,orbit_congr he]

end LiAngular
set_option maxHeartbeats 1200000
open Set

namespace LiAngular
open LiScreen LiSTO
def major (v : Orb) (q : P) := deviation q.1 q.2 * density q.1 * ‖v q.2‖^2

theorem major_bound (v : Orb) : Integrable (major v) ∧ (∫ q, major v q) ≤ 1/5*‖v‖^2 := by
  have hi := (Lp.memLp v).norm.integrable_sq
  have hm : Integrable (major v) := by
    have hd := density_int.1.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space)))
    have hv := hi.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Space)))
    refine ((density_int.1.mul_prod hi).const_mul 200).mono_nonneg ((dev_cont.aestronglyMeasurable.mul hd).mul hv) ?_ ?_
    · exact ae_of_all _ fun q => mul_nonneg (mul_nonneg (dev_nonneg _ _) (density_nonneg _)) (sq_nonneg _)
    refine ae_of_all _ fun q => ?_
    rw [major,← mul_assoc (200:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (dev_le _ _) (density_nonneg _)) (sq_nonneg _)
  refine ⟨hm,?_⟩
  rw [Measure.volume_eq_prod] at hm ⊢; rw [integral_prod_symm _ hm,lp_norm_sq,← integral_const_mul]
  refine integral_mono_ae hm.integral_prod_right (hi.const_mul _) ?_
  filter_upwards [volume.ae_ne (0:Space)] with y hy
  simp only [major,integral_mul_const]; exact mul_le_mul_of_nonneg_right (dev_row hy) (sq_nonneg _)
def center (x y : Space) := ((4/11 - db (middle ‖x‖ ‖y‖) : ℝ):ℂ) * LiSTO.orbital x
theorem center_zero (v : Orb) (hv : v ∈ radialSpaceᗮ) (y : Space) : (∫ x, star (v x)*center x y) = 0 := by
  have hc : Continuous (fun x => center x y) := by
    have hd := db_cont (show Continuous (fun x : Space => middle ‖x‖ ‖y‖) by
      unfold middle; fun_prop) (fun _ => Real.sqrt_nonneg _)
    have hp := continuous_raw data
    unfold center LiSTO.orbital; fun_prop
  have hm : MemLp (fun x => center x y) 2 := by
    refine (LiSTO.mem.norm.const_mul 5).mono' hc.aestronglyMeasurable ?_
    filter_upwards with x
    have h : 0 ≤ middle ‖x‖ ‖y‖ := Real.sqrt_nonneg _
    rw [center,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) (norm_nonneg _)
    constructor <;> linarith only [db_le h,db_nonneg h]
  have hr : radialOrb (hm.toLp _) := radial_norm hm.coeFn_toLp fun x z hx => by simp only [center,LiSTO.orbital,hx]
  have he := (Submodule.mem_orthogonal _ _).mp hv _ hr
  have h₁ : ⟪v,hm.toLp _⟫_ℂ = 0 := inner_eq_zero_symm.mp he
  rw [orb_inner] at h₁; exact (integral_congr_ae (hm.coeFn_toLp.symm.mono fun x hx => congrArg (star (v x) * ·) hx)).trans h₁
def residualTerm (v : Orb) (q : P) := star (v q.1) * ((db (middle ‖q.1‖ ‖q.2‖) - db ‖q.1-q.2‖ : ℝ):ℂ) *
    LiSTO.orbital q.1 * star (LiSTO.orbital q.2) * v q.2
theorem residual_bound (v : Orb) (q : P) : ‖residualTerm v q‖ ≤ (major v q+major v q.swap)/2 := by
  obtain ⟨x,y⟩ := q
  let a := Real.sqrt (budget ‖x‖)
  let b := Real.sqrt (budget ‖y‖)
  have ha : a^2 = budget ‖x‖ := Real.sq_sqrt (budget_pos (norm_nonneg _)).le
  have hb : b^2 = budget ‖y‖ := Real.sq_sqrt (budget_pos (norm_nonneg _)).le
  have hp : 0 < a*b := mul_pos (Real.sqrt_pos.mpr (budget_pos (norm_nonneg _))) (Real.sqrt_pos.mpr (budget_pos (norm_nonneg _)))
  have he : |db (middle ‖x‖ ‖y‖) - db ‖x-y‖| = deviation x y * (a*b) := by
    rw [abs_sub_comm,deviation]; exact (div_mul_cancel₀ _ hp.ne').symm
  simp only [residualTerm,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,he, major,density,Prod.swap_prod_mk,dev_symm y x,← ha,← hb]
  linarith only [mul_nonneg (dev_nonneg x y) (sq_nonneg (a*‖LiSTO.orbital x‖*‖v y‖-b*‖LiSTO.orbital y‖*‖v x‖))]
theorem residual_int (v : Orb) : Integrable (residualTerm v) ∧ ‖∫ q, residualTerm v q‖ ≤ 1/5*‖v‖^2 := by
  have hm : Measurable (residualTerm v) := by
    have hv := (Lp.stronglyMeasurable v).measurable
    have hp := continuous_raw data
    unfold residualTerm middle db LiSTO.orbital
    fun_prop
  obtain ⟨hi,he⟩ := major_bound v
  have hs : Integrable (fun q : P => major v q.swap) := hi.swap
  have hk : Integrable (fun q => (major v q+major v q.swap)/2) := (hi.add hs).div_const _
  have h := ae_of_all (volume : Measure P) (residual_bound v)
  refine ⟨hk.mono' hm.aestronglyMeasurable h,(norm_integral_le_of_norm_le hk h).trans ?_⟩
  rw [integral_div,integral_add hi hs,Measure.volume_eq_prod,integral_prod_swap]; rw [Measure.volume_eq_prod] at he; linarith only [he]

theorem nonradial (v : Orb) (hv : v ∈ radialSpaceᗮ) : |pExchange v| ≤ 1/5*‖v‖^2 := by
  let k := rank p p
  have h : LiSTO.form k v = (∫ q, residualTerm v q).re := by
    have hi := form_int (k := k) (rank_mem p p) v
    have hj := (residual_int v).1
    unfold LiSTO.form; rw [Measure.volume_eq_prod] at hi hj ⊢; rw [integral_prod_symm _ hi,integral_prod_symm _ hj]
    congr 1
    apply integral_congr_ae
    filter_upwards [hi.prod_left_ae,hj.prod_left_ae,p_ae] with y hy hz hp
    rw [← sub_eq_zero,← integral_sub hy hz]
    refine (integral_congr_ae (g := fun x => star (v x)*center x y * (star (LiSTO.orbital y)*v y)) ?_).trans ?_
    · filter_upwards [p_ae] with x hx
      simp only [k,rank,factor,center,residualTerm,hx,hp,Complex.ofReal_sub]; ring
    rw [integral_mul_const,center_zero v hv,zero_mul]
  have e : modelKernel = ((9967237/10000000:ℝ):ℂ) • k := by
    funext x y; simp only [modelKernel,k,rank,factor,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]; ring
  rw [pExchange,e,form_scale,h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 9967237/10000000)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans ((Complex.abs_re_le_norm _).trans (residual_int v).2)
theorem exchange_radial {u : H1} {φ : Wave} (h : CoreBound 3 u φ) {a : Orb} (ha : radialOrb a) : radialOrb (Rφ (exchangeKernel φ) a) := by
  apply radial_invariant
  intro U
  have hm := Rφ_ae (exchange_mem (rep_mem h.2.2.2)) a
  have hrot := Measure.ae_ae_of_ae_prod (li_core_rotation u φ h U)
  filter_upwards [hm,U.measurePreserving.quasiMeasurePreserving.ae hm,hrot] with y hy hy' hr
  rw [hy,hy',kernelFn,kernelFn]
  conv_lhs => rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hrot,ha.invariant U] with x hx hx'
  have hc : covariance φ (U x) (U y) = covariance φ x y := by
    rw [covariance,covariance]
    conv_lhs => rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [hx,hr] with z h₁ h₂
    change φ (U x) (U z) = φ x z at h₁
    change φ (U y) (U z) = φ y z at h₂; rw [h₁,h₂]
  rw [exchangeKernel,exchangeKernel,hx',hc,← map_sub,U.norm_map]
theorem exchange_hermitian (φ : Wave) (x y : Space) : conj (exchangeKernel φ x y) = exchangeKernel φ y x := by
  rw [exchangeKernel,exchangeKernel,map_mul,Complex.conj_ofReal,norm_sub_rev,covariance, covariance,← integral_conj]
  congr 1; exact integral_congr_ae (ae_of_all _ fun _ => by simp [mul_comm])

theorem exchange_orthogonal {u : H1} {φ : Wave} (h : CoreBound 3 u φ) {a b : Orb} (ha : radialOrb a) (hb : b ∈ radialSpaceᗮ) :
    LiSTO.form (exchangeKernel φ) (a+b) = LiSTO.form (exchangeKernel φ) a + LiSTO.form (exchangeKernel φ) b := by
  let k := exchangeKernel φ
  have hm : MemLp (waveFn k) 2 := exchange_mem (rep_mem h.2.2.2)
  have he (f : Orb) : LiSTO.form k f = (⟪Rφ k f,f⟫_ℂ).re := by
    rw [Rφ_pairing hm,LiSTO.form]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ => by unfold waveFn;ring)
  have hz : ⟪Rφ k a,b⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hb _ (exchange_radial h ha)
  have hz' : ⟪Rφ k b,a⟫_ℂ = 0 := by
    rw [← map_zero (starRingEnd ℂ),← hz,Rφ_pairing hm,Rφ_pairing hm,← integral_conj, Measure.volume_eq_prod,← integral_prod_swap]
    apply integral_congr_ae
    filter_upwards with q
    simp only [waveFn,k,Prod.swap,map_mul,exchange_hermitian,Complex.star_def,starRingEnd_self_apply]; ring
  rw [he,he,he,map_add,inner_add_left,inner_add_right,inner_add_right,hz,hz', zero_add,add_zero,Complex.add_re]
theorem A_pos {u : H1} {φ : Wave} (h : CoreBound 3 u φ) : 0 < liA φ 0 ∧ ∀ x, liA φ 0/2 ≤ liA φ x := by
  constructor
  · have hn (q : P) : 0 ≤ db ‖(0:Space)-q.1‖ * ‖waveFn φ q‖^2 := mul_nonneg (db_nonneg (norm_nonneg _)) (sq_nonneg _)
    refine lt_of_le_of_ne (integral_nonneg hn) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) (db_mass h 0)).mp he.symm
    have hg : waveMass φ = 0 := by
      unfold waveMass; rw [← integral_zero (μ := (volume : Measure P)) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [hz,Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne (0:Space))] with q hq hx
      have hp : 0 < db ‖(0:Space)-q.1‖ := by
        rw [zero_sub,norm_neg,db]
        have := norm_pos_iff.mpr hx
        positivity
      exact (mul_eq_zero.mp hq).resolve_left hp.ne'
    exact one_ne_zero (h.mass.symm.trans hg)
  intro x
  have hm (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : db s ≤ db t := by
    have ht := hs.trans hst
    rw [db,db,div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hd : liA φ 0 ≤ liA φ x + liA φ (-x) := by
    unfold liA; rw [← integral_add (db_mass h x) (db_mass h (-x))]
    refine integral_mono (db_mass h _) ((db_mass h _).add (db_mass h _)) fun q => ?_
    simp only [zero_sub,norm_neg,← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have he := norm_add_le (x-q.1) (-x-q.1)
    rw [show x-q.1+(-x-q.1) = -(q.1+q.1) by abel,norm_neg,← two_smul ℝ, norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
    rcases le_total ‖x-q.1‖ ‖-x-q.1‖ with h₁|h₁
    · exact (hm _ _ (norm_nonneg _) (by linarith only [he,h₁] : ‖q.1‖ ≤ ‖-x-q.1‖)).trans (le_add_of_nonneg_left (db_nonneg (norm_nonneg _)))
    exact (hm _ _ (norm_nonneg _) (by linarith only [he,h₁] : ‖q.1‖ ≤ ‖x-q.1‖)).trans (le_add_of_nonneg_right (db_nonneg (norm_nonneg _)))
  rw [LiScreen.radial h (norm_neg x).symm] at hd; linarith

end LiAngular

namespace LiAngular
open HydrogenAngular LiModes LiScreen
def amplitude (v : Rad) (r : ℝ) := (v r/(r:ℂ))*wave zeroMode 0
theorem lift_mem (v : Rad) : MemLp (orbital zeroMode v) 2 volume :=
  orbital_mem _ (Lp.stronglyMeasurable v).measurable (Lp.memLp v).norm.integrable_sq
def liftRad (v : Rad) : Orb := (lift_mem v).toLp _
theorem lift_ae (v : Rad) : (liftRad v : Space → ℂ) =ᵐ[volume] orbital zeroMode v := (lift_mem v).coeFn_toLp
theorem lift_radial (v : Rad) : radialOrb (liftRad v) := radial_of_test ⟨_,lift_ae v⟩
theorem lift_pair (a b : Rad) : ⟪liftRad a,liftRad b⟫_ℂ = ∫ r, star (a r)*b r ∂dr := by
  have he := orbital_pair zeroMode zeroMode (lift_mem a) (lift_mem b)
  rw [ite_eq_left rfl] at he; rw [orb_inner]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [lift_ae a,lift_ae b] with x h₁ h₂
  rw [h₁,h₂]; rfl
theorem wave_mass : 4*Real.pi*‖wave zeroMode 0‖^2 = 1 := by
  have h := wave_orthonormal zeroMode zeroMode
  have h₁ : surface.real univ = 4*Real.pi := by
    rw [Measure.toSphere_real_apply_univ]
    norm_num [Space,Measure.real,ENNReal.toReal_ofReal (show 0 ≤ Real.pi*4/3 by positivity)]; ring
  rw [ite_eq_left rfl] at h
  simp only [wave_zero,integral_const,h₁,Complex.real_smul, Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_mul] at h
  exact_mod_cast h
theorem lift_weight (v : Rad) (T : ℝ → ℝ) : (∫ x, T ‖x‖*‖liftRad v x‖^2) = ∫ r, T r*‖v r‖^2 ∂dr := by
  have he : ∀ᵐ x : Space, T ‖x‖*‖liftRad v x‖^2 = T ‖x‖*‖amplitude v ‖x‖‖^2 := by
    filter_upwards [lift_ae v] with x hx
    rw [hx,orbital,wave_zero]; rfl
  rw [integral_congr_ae he,integral_radial (fun r => T r*‖amplitude v r‖^2), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr; rw [amplitude,norm_mul,norm_div,mul_pow,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]; field_simp
  linear_combination T r * ‖v r‖^2 * wave_mass
def kernelScale (v : Rad) (r s : ℝ) := 9967237/10000000 * (star (amplitude v r) * ((LiSTO.scale*LiSTO.raw LiSTO.data r:ℝ):ℂ) *
      ((LiSTO.scale*LiSTO.raw LiSTO.data s:ℝ):ℂ) * amplitude v s).re
theorem kernel_scale_eq (v : Rad) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 4*Real.pi*(4*Real.pi*(kernelScale v r s*(4/11-shell r s))*r^2)*s^2 =
      LiMesh.exactKernel r s*(star (v r)*v s).re := by
  have he : (star (amplitude v r) * ((LiSTO.scale*LiSTO.raw LiSTO.data r:ℝ):ℂ) * ((LiSTO.scale*LiSTO.raw LiSTO.data s:ℝ):ℂ) * amplitude v s).re =
      ‖wave zeroMode 0‖^2 * LiSTO.scale^2 * LiSTO.raw LiSTO.data r * LiSTO.raw LiSTO.data s / (r*s) * (star (v r)*v s).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1; simp only [amplitude,Complex.star_def,map_mul,map_div₀,Complex.conj_ofReal]
    push_cast; rw [← Complex.conj_mul']; ring
  have hm : 4*Real.pi*(4*Real.pi)*‖wave zeroMode 0‖^2*LiSTO.scale^2 = (Real.sqrt (LiSTO.moment 0))⁻¹^2 := by
    rw [mul_assoc (4*Real.pi) (4*Real.pi),wave_mass,mul_one,LiSTO.scale, inv_pow,inv_pow,Real.sq_sqrt LiSTO.positive.le,Real.sq_sqrt
        (mul_nonneg (by positivity) LiSTO.positive.le)]
    have := LiSTO.positive
    field_simp
  rw [kernelScale,he,LiMesh.exactKernel,LiMesh.profile,LiMesh.profile]
  have ht : r^2*s^2/(r*s) = r*s := by field_simp
  calc
    _ = 9967237/10000000 * (4/11-shell r s) * (4*Real.pi*(4*Real.pi)*‖wave zeroMode 0‖^2*LiSTO.scale^2) *
        LiSTO.raw LiSTO.data r * LiSTO.raw LiSTO.data s * (r^2*s^2/(r*s)) * (star (v r)*v s).re := by ring
    _ = _ := by rw [hm,ht]; ring
def reference (v : Rad) (q : P) := kernelScale v ‖q.1‖ ‖q.2‖ * (4/11-db ‖q.1-q.2‖)
theorem reference_form (v : Rad) : Integrable (reference v) ∧ pExchange (liftRad v) = ∫ q, reference v q := by
  let b := liftRad v
  let f (q : P) := star (b q.1) * LiSTO.modelKernel q.1 q.2 * b q.2
  have hi : Integrable f := by
    have hk : MemLp (waveFn LiSTO.modelKernel) 2 := by
      have he : waveFn LiSTO.modelKernel = fun q => ((9967237/10000000:ℝ):ℂ) * waveFn (LiSTO.rank LiSTO.p LiSTO.p) q := by
        funext q; simp only [waveFn,LiSTO.modelKernel,LiSTO.rank,LiSTO.factor,Complex.ofReal_mul]; ring
      rw [he]; exact (LiSTO.rank_mem _ _).const_mul _
    exact LiSTO.form_int hk b
  have he : (fun q => (f q).re) =ᵐ[volume] reference v := by
    have ha := (LiSTO.p_ae.and (lift_ae v))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha, Measure.quasiMeasurePreserving_snd.ae ha] with q hx hy
    simp only [f,b,LiSTO.modelKernel,reference,kernelScale,hx.1,hy.1,hx.2,hy.2,orbital,
      wave_zero,LiSTO.orbital,amplitude,Complex.star_def,Complex.conj_ofReal]
    rw [← Complex.re_ofReal_mul,← Complex.re_mul_ofReal]
    congr 1
    push_cast; ring
  exact ⟨hi.re.congr he,(integral_re hi).symm.trans (integral_congr_ae he)⟩
open Rotation Universal in

theorem reference_row (v : Rad) {y : Space} (hy : y ≠ 0) (hi : Integrable (fun x => reference v (x,y))) :
    (∫ x, reference v (x,y)) = 4*Real.pi * ∫ r, kernelScale v r ‖y‖ * (4/11-shell r ‖y‖)*r^2 ∂dr := by
  have hm : Measurable (fun x => reference v (x,y)) := by
    have hv := (Lp.stronglyMeasurable v).measurable
    have hs := LiSTO.continuous_raw LiSTO.data
    unfold reference kernelScale amplitude db
    fun_prop
  have h₁ : ∀ᵐ x : Space, (∫ g, reference v (act g x,y) ∂law) = kernelScale v ‖x‖ ‖y‖*(4/11-shell ‖x‖ ‖y‖) := by
    filter_upwards [volume.ae_ne (0:Space)] with x hx
    have hc : Continuous (fun z : Space => db ‖z-y‖) := db_cont (by fun_prop) (fun _ => norm_nonneg _)
    have he := integral_map (μ := law) (continuous_orbit x).measurable.aemeasurable hc.aestronglyMeasurable
    rw [orbit_law,hpsSphere,integral_map (by fun_prop) hc.aestronglyMeasurable] at he
    simp only [zero_add,sphere_shell (norm_pos_iff.mpr hx) hy] at he
    have ht : Integrable (fun g => db ‖act g x-y‖) law := (integrable_const (5:ℝ)).mono' (hc.comp (continuous_orbit x)).aestronglyMeasurable
        (ae_of_all _ fun _ => by
          rw [Real.norm_of_nonneg (db_nonneg (norm_nonneg _))];exact db_le (norm_nonneg _))
    simp only [reference,norm_act,integral_const_mul,integral_sub (integrable_const _) ht, integral_const,probReal_univ,one_smul,he]
  rw [average_integral hm hi,integral_congr_ae h₁]; exact integral_radial (fun r => kernelScale v r ‖y‖*(4/11-shell r ‖y‖))

theorem exchange_lift (v : Rad) : pExchange (liftRad v) = LiMesh.Xcost v := by
  obtain ⟨hi,h⟩ := reference_form v
  rw [h,Measure.volume_eq_prod,integral_prod_symm _ hi]
  have he : ∀ᵐ y : Space, (∫ x, reference v (x,y)) = 4*Real.pi*(∫ r, kernelScale v r ‖y‖*(4/11-shell r ‖y‖)*r^2 ∂dr) := by
    filter_upwards [volume.ae_ne (0:Space),hi.prod_left_ae] with y hy hiy
    exact reference_row v hy hiy
  change _ = ∫ z, LiMesh.integrand v z ∂LiMesh.twoRad
  rw [integral_congr_ae he,integral_radial (fun s => 4*Real.pi*(∫ r, kernelScale v r s*(4/11-shell r s)*r^2 ∂dr)),
    ← integral_const_mul,integral_prod_symm _ (LiMesh.integrand_int v)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [← integral_const_mul,← integral_mul_const,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => Eq.trans ?_ (kernel_scale_eq v hr hs)
  ring
theorem hyd_phase : ∃ z : ℂ, ‖z‖^2 = 1 ∧ (orbital zeroMode (fun r => (ground r:ℂ))) =ᵐ[volume] (fun x => z*hyd1s 3 x) := by
  let z := (Real.sqrt 108:ℂ)*wave zeroMode 0/(Real.sqrt ((3:ℝ)^3/Real.pi):ℂ)
  refine ⟨z,?_,?_⟩
  · have hp := Real.pi_pos
    unfold z
    rw [norm_div,norm_mul,div_pow,mul_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,sq_abs,sq_abs,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp; linarith only [wave_mass]
  filter_upwards [hyd1s_ae (by norm_num : (0:ℝ) < 3),volume.ae_ne (0:Space)] with x hx hn
  rw [orbital,ground,wave_zero,hx,hydFn]
  have hp : (Real.sqrt ((3:ℝ)^3/Real.pi):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h₁ : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  unfold z; simp only [Complex.ofReal_mul]; field_simp
theorem hyd_radial : radialOrb (hyd1s 3) := radial_norm (hyd1s_ae (by norm_num)) (fun _ _ he => by simp only [hydFn,he])

theorem hyd_pair (a b : Rad) : ‖⟪hyd1s 3,liftRad a + liftRad b⟫_ℂ‖^2 = ‖∫ x, (ground x:ℂ)*(a x+b x) ∂dr‖^2 := by
  obtain ⟨z,hz,he⟩ := hyd_phase
  have hm : MemLp (orbital zeroMode (fun r => (ground r:ℂ))) 2 volume := ((Lp.memLp (hyd1s 3)).const_mul z).ae_eq he.symm
  have h₁ : (liftRad a + liftRad b : Orb) =ᵐ[volume] orbital zeroMode (fun x => a x+b x) := by
    filter_upwards [lift_ae a,lift_ae b,Lp.coeFn_add (liftRad a) (liftRad b)] with x ha hb hh
    simp only [hh,Pi.add_apply,ha,hb,orbital,add_div,add_mul]
  have h₂ := orbital_pair zeroMode zeroMode hm ((Lp.memLp _).ae_eq h₁)
  simp only [↓reduceIte,Complex.conj_ofReal] at h₂
  have ha : (∫ x, (ground x:ℂ)*(a x+b x) ∂dr) = conj z * ⟪hyd1s 3,liftRad a + liftRad b⟫_ℂ := by
    rw [← h₂,orb_inner,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he,h₁] with x hx hy
    rw [hx,hy,map_mul,mul_assoc,Complex.star_def]
  rw [ha,norm_mul,mul_pow,Complex.norm_conj,hz,one_mul]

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

end W4Ionization.Unconditional
