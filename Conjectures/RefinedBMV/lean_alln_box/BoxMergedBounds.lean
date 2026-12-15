import BoxMargin
import BoxScale

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

/-- The full factor, its absolute majorant, and the four polynomial planes
used by the rounded row products. -/
structure BoxRoundedFactor (d : ℕ) where
  full : BoxPolyPlane
  major : BoxPolyPlane
  signed : BoxPolyPlane
  kept : BoxPolyPlane
  norm : BoxPolyPlane
  upperNorm : BoxPolyPlane
  majorizes : ∀ i j, BoxMajorizes (major i j) (full i j)
  retained : ∀ i j, BoxUnder (kept i j) (major i j)
  rounded : BoxApproxPlane (fun i j => boxPrefix d (full i j).coeff) signed norm upperNorm

def boxTriplePlane (g h : BoxPolyPlane) := boxPolyCauchy (boxPolyCauchy g g) h

private def crop (d : ℕ) (g : BoxPolyPlane) : BoxPolyPlane :=
  fun i j => boxPrefix d (g i j).coeff

private theorem agrees_triple (d : ℕ) (g h : BoxPolyPlane) (k l : ℕ) :
    BoxAgrees d (boxTriplePlane g h k l) (boxTriplePlane (crop d g) (crop d h) k l) := by
  have eqn (a : BoxPolyPlane) (i j : ℕ) : BoxAgrees d (a i j) (crop d a i j) := by
    intro t ht
    simp [crop,box_prefix_coeff,ht]
  exact box_agrees_cauchy (fun i j => box_agrees_cauchy (eqn g) (eqn g) i j) (eqn h) k l

private theorem full_major {d : ℕ} (g h : BoxRoundedFactor d) (k l : ℕ) :
    BoxMajorizes (boxTriplePlane g.major h.major k l) (boxTriplePlane g.full h.full k l) :=
  box_majorizes_cauchy k l (fun i _ j _ =>
    box_majorizes_cauchy i j (fun a _ b _ => g.majorizes a b) (fun a _ b _ => g.majorizes a b))
    (fun a _ b _ => h.majorizes a b)

private theorem keep_under {d : ℕ} (g h : BoxRoundedFactor d) (k l : ℕ) :
    BoxUnder (boxTriplePlane g.kept h.kept k l) (boxTriplePlane g.major h.major k l) :=
  box_under_cauchy (fun i j => box_under_cauchy g.retained g.retained i j) h.retained k l

/-- The signed prefix and three integer scalar bounds suffice to certify a
merged-factor coefficient. All four convolutions reuse the same input planes. -/
theorem box_merged_margin {d : ℕ} (g h p q : BoxRoundedFactor d) (k l : ℕ)
    (r : BoxIntegerJet) (upper : ℚ)
    (hsigned : ∀ j ≤ d, (r.atDegree j : ℚ) =
      (boxTriplePlane g.signed h.signed k l - boxTriplePlane p.signed q.signed k l).coeff j)
    (hmass : (boxTriplePlane g.major h.major k l + boxTriplePlane p.major q.major k l).eval 1 ≤ upper)
    (herr : (boxTriplePlane g.upperNorm h.upperNorm k l).eval 1 +
      (boxTriplePlane p.upperNorm q.upperNorm k l).eval 1 -
      (boxTriplePlane g.norm h.norm k l).eval 1 - (boxTriplePlane p.norm q.norm k l).eval 1 +
      upper - (∑ j ∈ range (d+1),
        (boxTriplePlane g.kept h.kept k l + boxTriplePlane p.kept q.kept k l).coeff j) ≤ (r.err:ℚ))
    (hcheck : r.signCheck d = true) (e : ℝ) (he : InRange 22 e) :
    0 < evalRat (boxTriplePlane g.full h.full k l-boxTriplePlane p.full q.full k l) (22*e) := by
  apply box_margin_sound d _ _ _ r (box_majorizes_sub (full_major g h k l) (full_major p q k l))
    (fun j => by
      simp only [coeff_add]
      exact ⟨add_nonneg ((keep_under g h k l) j).1 ((keep_under p q k l) j).1,
        add_le_add ((keep_under g h k l) j).2 ((keep_under p q k l) j).2⟩)
    _ upper _ hmass herr hcheck e he
  have hr := box_prefix_rounding_bound (box_approx_triple g.rounded h.rounded)
    (box_approx_triple p.rounded q.rounded) k l d
  apply le_trans _ hr
  apply sum_le_sum; intro j hj
  have hd := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [hsigned j hd]
  simp only [coeff_sub]
  rw [agrees_triple d g.full h.full k l j hd,agrees_triple d p.full q.full k l j hd]
  exact le_rfl

end
end RefinedBMV.AllNCubic.Interior
