module
public import Mathlib

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

namespace Analytic
open Filter Set
open scoped Topology ContDiff

def well (a x : ℝ) := a/2*x^2
def bump (t x : ℝ) := well (-1) x + (t*x)^2/(t^2+x^2)
def cubic (g L b x : ℝ) := well (-g) x + L/6*x^3+b*x
def scaled (a : ℝ) := cubic a (2*a) 0
def rise (a : ℝ) := scaled a 0-scaled a 1

theorem first (a x : ℝ) : HasDerivAt (well a) (a*x) x := by
  unfold well
  convert ((hasDerivAt_id' x).pow 2).const_mul (a/2) using 1
  ring

theorem second (a : ℝ) : deriv (deriv (well a)) = fun _ => a := by
  rw [show deriv (well a) = fun x => a*x from funext fun x => (first a x).deriv]
  ext
  simp

theorem flatten {g : ℝ} (hg : 0 < g) :
    deriv (well (-g)) 0 = 0 ∧ deriv (deriv (well (-g))) 0 = -g ∧
    ∀ x, |deriv (deriv (well 0)) x-deriv (deriv (well (-g))) x| = g ∧
      deriv (well 0) x = 0 ∧ deriv (deriv (well 0)) x = 0 := by
  simp [second,fun a x => (first a x).deriv,abs_of_pos hg]

theorem bumpDerivative {t : ℝ} (ht : 0 < t) :
    deriv (bump t) = fun x => -x + 2*t^4*x/(t^2+x^2)^2 := by
  funext x
  have d := hasDerivAt_id' x
  have h := (first (-1) x).fun_add (((d.const_mul t).pow 2).fun_div
    ((d.pow 2).const_add (t^2)) (by simp only [Pi.pow_apply]; positivity))
  unfold bump
  simp only [Pi.pow_apply] at h
  convert h.deriv using 1
  ring

theorem bumpCurvature {t : ℝ} (ht : 0 < t) : deriv (deriv (bump t)) 0 = 1 := by
  rw [bumpDerivative ht]
  have d := hasDerivAt_id' (0:ℝ)
  have e := (d.neg.fun_add ((d.const_mul (2*t^4)).fun_div
    (((d.pow 2).const_add (t^2)).pow 2) (by norm_num; positivity))).deriv
  simp only [Pi.pow_apply,Pi.neg_apply] at e
  rw [e]
  norm_num
  field_simp
  ring

theorem flipUniform {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |bump t x-well (-1) x| ≤ t^2 ∧ |deriv (bump t) x-deriv (well (-1)) x| ≤ t := by
  constructor
  · rw [bump,add_sub_cancel_left,abs_of_nonneg (by positivity),
      div_le_iff₀ (by positivity : 0 < t^2+x^2)]
    linarith [pow_nonneg ht.le 4]
  · rw [bumpDerivative ht,(first _ _).deriv,neg_one_mul,add_sub_cancel_left,
      abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*t^4),
      abs_of_pos (by positivity : 0 < (t^2+x^2)^2),div_le_iff₀ (by positivity)]
    have u : 2*t*|x| ≤ t^2+x^2 := by nlinarith [sq_nonneg (t-|x|),sq_abs x]
    have h := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ t^3)
    linarith [show 0 ≤ t^3*x^2 by positivity,show 0 ≤ t*x^4 by positivity]

theorem indexFlip {D F : ℝ} (hd : 0 < D) (hf : 0 < F) :
    ∃ t > 0, (∀ x, AnalyticAt ℝ (bump t) x) ∧ ContDiff ℝ ∞ (bump t) ∧
      (∀ x, |bump t x-well (-1) x| ≤ D ∧ |deriv (bump t) x-deriv (well (-1)) x| ≤ F) ∧
      deriv (well (-1)) 0 = 0 ∧ deriv (bump t) 0 = 0 ∧ deriv (deriv (well (-1))) 0 = -1 ∧
      deriv (deriv (bump t)) 0 = 1 ∧ (∀ x ≠ 0, well (-1) x < well (-1) 0) ∧
      ∀ x ≠ 0, |x| < t → bump t 0 < bump t x := by
  let t := min (√D) F
  have ht : 0 < t := lt_min (Real.sqrt_pos.mpr hd) hf
  have l : t^2 ≤ D := ((sq_le_sq₀ ht.le (Real.sqrt_nonneg D)).mpr
    (min_le_left _ _)).trans (Real.sq_sqrt hd.le).le
  have smooth (x : ℝ) : AnalyticAt ℝ (bump t) x := by
    unfold bump well
    fun_prop (disch := positivity)
  refine ⟨t,ht,smooth,contDiff_iff_contDiffAt.mpr (fun x => (smooth x).contDiffAt),
    fun x => ⟨(flipUniform ht x).1.trans l,(flipUniform ht x).2.trans (min_le_right _ _)⟩,
    by simp [(first _ _).deriv],by simp [bumpDerivative ht],by rw [second],bumpCurvature ht,?_,?_⟩
  · intro x hx
    unfold well
    nlinarith [sq_pos_of_ne_zero hx]
  · intro x hx h
    have u := (sq_lt_sq₀ (abs_nonneg x) ht.le).mpr h
    rw [sq_abs] at u
    simp only [bump,well,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      zero_div,zero_add]
    field_simp
    linarith [mul_lt_mul_of_pos_left u (sq_pos_of_ne_zero hx)]

theorem force (g L b x : ℝ) : deriv (cubic g L b) x = -g*x+L/2*x^2+b := by
  have d := hasDerivAt_id' x
  unfold cubic
  convert (((first (-g) x).fun_add ((d.pow 3).const_mul (L/6))).fun_add
    (d.const_mul b)).deriv using 1
  ring

theorem hess (g L b x : ℝ) : deriv (deriv (cubic g L b)) x = -g+L*x := by
  rw [show deriv (cubic g L b) = _ from funext (force g L b)]
  have d := hasDerivAt_id' x
  convert (((d.const_mul (-g)).fun_add ((d.pow 2).const_mul (L/2))).sub_const (-b)).deriv using 1
  · simp [sub_neg_eq_add]
  ring

theorem square (g L b x : ℝ) :
    2*L*deriv (cubic g L b) x = (L*x-g)^2+2*L*b-g^2 := by
  rw [force]; ring

theorem cubicThreshold (g b : ℝ) {L : ℝ} (hl : 0 < L) :
    (∃ x, deriv (cubic g L b) x = 0) ↔ b ≤ g^2/(2*L) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*L)]
  constructor
  · rintro ⟨x,h⟩
    have e := square g L b x
    rw [h] at e
    linarith [sq_nonneg (L*x-g)]
  · intro h
    let x := (g+√(g^2-2*L*b))/L
    refine ⟨x,?_⟩
    have e := square g L b x
    rw [show L*x-g = √(g^2-2*L*b) by unfold x; field_simp; ring,
      Real.sq_sqrt (by linarith)] at e
    exact (mul_eq_zero.mp (show 2*L*deriv (cubic g L b) x = 0 by linarith)).resolve_left
      (by positivity)

theorem doubleRoot (g : ℝ) {L : ℝ} (hl : 0 < L) :
    (∀ x, deriv (cubic g L (g^2/(2*L))) x = 0 ↔ x = g/L) ∧
      deriv (deriv (cubic g L (g^2/(2*L)))) (g/L) = 0 := by
  constructor
  · intro x
    rw [force,eq_div_iff hl.ne']
    field_simp
    constructor
    · intro h
      nlinarith [sq_nonneg (L*x-g)]
    · intro h
      nlinarith [congrArg (· ^ 2) h]
  · rw [hess]; field_simp; ring

theorem annihilation {g L F : ℝ} (hl : 0 < L) (hf : g^2/(2*L) < F) :
    deriv (cubic g L 0) 0 = 0 ∧ deriv (deriv (cubic g L 0)) 0 = -g ∧
    (∀ x y, |deriv (deriv (cubic g L 0)) x-deriv (deriv (cubic g L 0)) y| = L*|x-y|) ∧
    (∀ x, |deriv (cubic g L F) x-deriv (cubic g L 0) x| = F ∧
      deriv (deriv (cubic g L F)) x = deriv (deriv (cubic g L 0)) x ∧ 0 < deriv (cubic g L F) x) ∧
    ∃ x, deriv (cubic g L (-F)) x = 0 := by
  have hp : 0 ≤ g^2/(2*L) := by positivity
  have a := hp.trans_lt hf
  refine ⟨by simp [force],by simp [hess],?_,?_,(cubicThreshold _ _ hl).mpr (by linarith)⟩
  · intro x y
    rw [hess,hess,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hl]
  · intro x
    refine ⟨by simp [force,abs_of_pos a],by rw [hess,hess],?_⟩
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2*L)
    rw [square]
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*L)).mp hf,sq_nonneg (L*x-g)]


theorem scaling (a x : ℝ) : scaled (2*a) x = 2*scaled a x ∧ rise a = a/6 := by
  unfold rise scaled cubic well
  constructor <;> ring

theorem endTypes {a : ℝ} (h : 0 < a) :
    deriv (scaled a) 0 = 0 ∧ deriv (scaled a) 1 = 0 ∧
    deriv (deriv (scaled a)) 0 < 0 ∧ 0 < deriv (deriv (scaled a)) 1 := by
  simp only [scaled,force,hess]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

private theorem vanishing {f : ℝ → ℝ → ℝ}
    (h : ∀ a > 0, ∀ x ∈ Icc (0:ℝ) 1, |f a x| ≤ a) :
    TendstoUniformlyOn f (fun _ => 0) (𝓝[>] (0:ℝ)) (Icc 0 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)] with a ha le
  intro x hx
  rw [dist_comm,Real.dist_eq,sub_zero]
  exact (h a ha x hx).trans_lt le

theorem unitRelativeError :
    TendstoUniformlyOn (fun a x => scaled (2*a) x-scaled a x) (fun _ => 0)
      (𝓝[>] (0:ℝ)) (Icc 0 1) ∧
    TendstoUniformlyOn (fun a x => deriv (scaled (2*a)) x-deriv (scaled a) x)
      (fun _ => 0) (𝓝[>] (0:ℝ)) (Icc 0 1) ∧
    ∀ a > 0, rise a = a/6 ∧ |rise (2*a)-rise a| / |rise a| = 1 := by
  refine ⟨vanishing ?_,vanishing ?_,?_⟩
  · rintro a ha x ⟨l,u⟩
    have b : |x^2*(x/3-1/2)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans (by nlinarith)
    rw [show scaled (2*a) x-scaled a x = a*(x^2*(x/3-1/2)) by unfold scaled cubic well; ring,
      abs_mul,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le b
  · rintro a ha x ⟨l,u⟩
    rw [show deriv (scaled (2*a)) x-deriv (scaled a) x = a*(x^2-x) by
          simp only [scaled,force]; ring,abs_mul,abs_of_pos ha]
    apply mul_le_of_le_one_right ha.le
    rw [abs_le]
    constructor <;> nlinarith
  · intro a ha
    refine ⟨(scaling a 0).2,?_⟩
    rw [(scaling (2*a) 0).2,(scaling a 0).2,show 2*a/6-a/6 = a/6 by ring,div_self (by positivity)]
