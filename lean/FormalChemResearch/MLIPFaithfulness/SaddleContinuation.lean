module
public import Mathlib

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

open Metric Set
open scoped NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def curvature (V : E → ℝ) := fderiv ℝ (gradient V)

structure Slice (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  ref : E → ℝ
  pred : E → ℝ
  center : E
  R : ℝ
  gap : ℝ
  L : ℝ
  force : ℝ
  err : ℝ
  gap_pos : 0 < gap
  slope : 0 ≤ L
  stationary : gradient ref center = 0
  pre : E →L[ℝ] E
  cancel : ∀ v, pre (curvature ref center v) = v
  faithful : Function.Injective pre
  size : ‖pre‖ ≤ 1 / gap
  differentiable : ∀ z ∈ closedBall center R, DifferentiableAt ℝ pred z
  regular : ∀ z ∈ closedBall center R, DifferentiableAt ℝ (gradient pred) z
  drift : ∀ z ∈ closedBall center R, ‖curvature ref z - curvature ref center‖ ≤ L * ‖z-center‖
  residual : ‖gradient pred center‖ ≤ force
  defect : ∀ z ∈ closedBall center R, ‖curvature pred z - curvature ref z‖ ≤ err

namespace Slice
variable (s : Slice E) {r : ℝ}

structure Branch (r : ℝ) (y : E) : Prop where
  inside : y ∈ closedBall s.center r
  critical : gradient s.pred y = 0
  unique : ∀ z ∈ closedBall s.center r, gradient s.pred z = 0 → z = y

theorem combined {z : E} (hz : z ∈ closedBall s.center s.R) :
    ‖curvature s.pred z - curvature s.ref s.center‖ ≤ s.err + s.L * ‖z-s.center‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (curvature s.ref z) _).trans
    (add_le_add (s.defect z hz) (s.drift z hz))

def update (z : E) := z - s.pre (gradient s.pred z)

private theorem scaled {v : E} {b : ℝ} (hv : ‖v‖ ≤ b) :
    ‖s.pre v‖ ≤ b / s.gap := by
  have := s.gap_pos
  exact (s.pre.le_opNorm _).trans ((mul_le_mul s.size hv (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring)))

theorem contraction (hr : r ≤ s.R) {u v : E} (hu : u ∈ closedBall s.center r)
    (hv : v ∈ closedBall s.center r) :
    dist (s.update u) (s.update v) ≤ (s.err + s.L*r) / s.gap * dist u v := by
  have sub := closedBall_subset_closedBall (x := s.center) hr
  have h : ‖gradient s.pred u - gradient s.pred v - curvature s.ref s.center (u-v)‖ ≤
      (s.err + s.L*r) * ‖u-v‖ := by
    apply (convex_closedBall s.center r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => s.regular z (sub hz)) _ hv hu
    intro z hz
    exact (s.combined (sub hz)).trans (by
      rw [mem_closedBall, dist_eq_norm] at hz
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz s.slope))
  have bound := s.scaled h
  rw [map_sub, map_sub, s.cancel] at bound
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev, div_mul_eq_mul_div]
  convert bound using 2
  unfold update
  abel

theorem persistence (hr : 0 ≤ r) (hR : r ≤ s.R) (hc : s.err + s.L*r < s.gap)
    (hf : s.force ≤ (s.gap - s.err - s.L*r)*r) :
    ∃ y, s.Branch r y ∧ ‖y-s.center‖ ≤ s.force / (s.gap - s.err - s.L*r) := by
  have hg := s.gap_pos
  have hx := mem_closedBall_self (x := s.center) hr
  have hd := (norm_nonneg _).trans (s.defect _ (closedBall_subset_closedBall hR hx))
  have := s.slope
  let q : ℝ≥0 := ⟨(s.err + s.L*r)/s.gap, by positivity⟩
  have est (z) (hz : z ∈ closedBall s.center r) :
      dist (s.update z) s.center ≤ q.val * dist z s.center + s.force / s.gap := by
    refine (dist_triangle _ (s.update s.center) _).trans (add_le_add (s.contraction hR hz hx) ?_)
    simpa [update, dist_eq_norm] using s.scaled s.residual
  have inv : MapsTo s.update (closedBall s.center r) (closedBall s.center r) := by
    intro z hz
    refine mem_closedBall.mpr ((est z hz).trans ?_)
    refine (add_le_add (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) q.property) le_rfl).trans ?_
    dsimp [q]
    field_simp
    linarith
  let T := inv.restrict _ _ _
  have c : ContractingWith q T :=
    ⟨(div_lt_one hg).mpr hc, lipschitzWith_iff_dist_le_mul.mpr fun u v =>
      s.contraction hR u.property v.property⟩
  obtain ⟨y, fix, _⟩ := c.exists_fixedPoint ⟨_, hx⟩ (edist_ne_top _ _)
  have eq : s.update y = y := congrArg Subtype.val fix
  refine ⟨y, ⟨y.property, s.faithful (by rw [map_zero]; exact sub_eq_self.mp eq), ?_⟩, ?_⟩
  · intro z hz zero
    have h : Function.IsFixedPt T ⟨z,hz⟩ := by
      apply Subtype.ext
      change s.update z = z
      simp [update, zero]
    exact congrArg Subtype.val (c.fixedPoint_unique' h fix)
  · have e := est y y.property
    rw [eq, dist_eq_norm] at e
    dsimp [q] at e
    field_simp at e
    apply (le_div_iff₀ (by linarith : 0 < s.gap - s.err - s.L*r)).mpr
    linarith

theorem sharpHalfGap (hR : r ≤ s.R) (hc : s.err + s.L*r ≤ s.gap/2)
    (hf : 2*s.force/s.gap ≤ r) :
    ∃ y, s.Branch r y ∧ ‖y-s.center‖ ≤ s.force/(s.gap-s.err-s.L*r) ∧
      s.force/(s.gap-s.err-s.L*r) ≤ 2*s.force/s.gap := by
  have hg := s.gap_pos
  have h := (norm_nonneg _).trans s.residual
  have hr : 0 ≤ r := le_trans (by positivity) hf
  obtain ⟨y,b,d⟩ := s.persistence hr hR (by linarith)
    (by nlinarith [(div_le_iff₀ hg).mp hf, mul_le_mul_of_nonneg_right hc hr])
  refine ⟨y,b,d,?_⟩
  rw [div_le_div_iff₀ (by linarith : 0 < s.gap - s.err - s.L*r) hg]
  nlinarith [mul_le_mul_of_nonneg_right hc h]

theorem halfGap (hR : r ≤ s.R) (hc : s.err + s.L*r ≤ s.gap/2)
    (hf : 2*s.force/s.gap ≤ r) :
    ∃ y, s.Branch r y ∧ ‖y-s.center‖ ≤ 2*s.force/s.gap := by
  obtain ⟨y,b,d,h⟩ := s.sharpHalfGap hR hc hf
  exact ⟨y,b,d.trans h⟩

theorem forceRadius (hR : 2*s.force/s.gap ≤ s.R)
    (h : 4*s.L*s.force + 2*s.gap*s.err ≤ s.gap^2) :
    ∃ y, s.Branch (2*s.force/s.gap) y ∧ ‖y-s.center‖ ≤ 2*s.force/s.gap := by
  have := s.gap_pos
  apply s.halfGap hR _ le_rfl
  field_simp
  linarith

end Slice
