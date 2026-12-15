import Phase4AStripContraction
import Phase4AStripSound
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open Finset Polynomial
noncomputable section

def axisWeight {α γ : Type*} (d : StripData α γ) (ax : Axis) (e : ℝ) :=
  ∑ j ∈ d.anchors, ((if d.anchor j=ax then d.anchorWeight j e else 0) -
    ∑ i ∈ d.assigned j, if d.negative j i=ax then d.magnitude j i e else 0)

theorem group_lower {α γ : Type*} (d : StripData α γ) (axes : Finset Axis)
    (includeAnchor : ∀ j ∈ d.anchors, d.anchor j ∈ axes)
    (includeNeg : ∀ j ∈ d.anchors, ∀ i ∈ d.assigned j, d.negative j i ∈ axes)
    (shift k : Nat) (e : ℝ) :
    d.lower shift k e = ∑ ax ∈ axes, axisWeight d ax e * ax.moment shift k e := by
  classical
  unfold axisWeight StripData.lower
  simp only [sum_mul,sub_mul,sum_sub_distrib]
  rw [sum_comm (s := axes) (t := d.anchors),sum_comm (s := axes) (t := d.anchors)]
  apply congrArg₂ (·-·)
  · apply sum_congr rfl
    intro j hj
    simp [ite_mul,includeAnchor j hj]
  · apply sum_congr rfl
    intro j hj
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp [ite_mul,includeNeg j hj i hi]

theorem lower_le_projection {α γ : Type*} (d : StripData α γ) (axes : Finset Axis)
    (includeAnchor : ∀ j ∈ d.anchors, d.anchor j ∈ axes)
    (includeNeg : ∀ j ∈ d.anchors, ∀ i ∈ d.assigned j, d.negative j i ∈ axes)
    (shift k : Nat) {e : ℝ} (he : InRange 22 e)
    (p : Axis → Polynomial ℚ)
    (positive : ∀ ax ∈ axes, 0 ≤ ax.base shift-(1/22:ℝ)*(ax.step+ax.degree))
    (bounded : ∀ ax ∈ axes, axisWeight d ax e ≤ evalRat (p ax) (22*e)) :
    d.lower shift k e ≤ ∑ ax ∈ axes, evalRat (p ax) (22*e)*ax.moment shift k e := by
  rw [group_lower d axes includeAnchor includeNeg]
  exact sum_le_sum fun ax ha => mul_le_mul_of_nonneg_right (bounded ax ha)
    (axis_moment_nonneg ax shift k he.1.le he.2 (positive ax ha))

def basis (d j : Nat) (x : ℝ) := (d.choose j:ℝ)*x^j*(1-x)^(d-j)

theorem basis_nonneg (d j : Nat) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ basis d j x := by unfold basis; positivity [hx.1,sub_nonneg.mpr hx.2]

theorem control_lower (f : Polynomial ℚ) (D : Nat) (hd : f.natDegree ≤ D) (cs : Nat → ℚ)
    (h : ∀ j ∈ range (D+1), (cs j:ℝ)*(D.choose j:ℝ) ≤
      controlNumerator D j (fun i => (f.coeff i:ℝ))) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∑ j ∈ range (D+1), (cs j:ℝ)*basis D j x ≤ evalRat f x := by
  rw [evalRat,aeval_def,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd),power_to_bernstein]
  apply sum_le_sum; intro j hj
  unfold basis
  have alg (r : ℚ) : algebraMap ℚ ℝ r = (r:ℝ) := rfl
  simpa only [alg,mul_assoc] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h j hj) (pow_nonneg hx.1 j)) (pow_nonneg (sub_nonneg.mpr hx.2) (D-j))

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
