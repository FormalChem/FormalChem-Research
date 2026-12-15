import BoxMajorants

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

abbrev BoxPolyPlane := ℕ → ℕ → Polynomial ℚ

/-- The lower-mass plane dominates the rounded entries. The increment from the
lower to the upper mass dominates their coefficientwise rounding errors. -/
def BoxApproxPlane (f r a u : BoxPolyPlane) :=
  ∀ k l, BoxMajorizes (a k l) (r k l) ∧ BoxMajorizes (u k l-a k l) (f k l-r k l)

theorem box_approx_cauchy {f r a u g s b v : BoxPolyPlane}
    (h : BoxApproxPlane f r a u) (h' : BoxApproxPlane g s b v) :
    BoxApproxPlane (boxPolyCauchy f g) (boxPolyCauchy r s)
      (boxPolyCauchy a b) (boxPolyCauchy u v) := by
  intro k l
  constructor
  · exact box_majorizes_cauchy k l (fun i _ j _ => (h i j).1) (fun i _ j _ => (h' i j).1)
  · unfold boxPolyCauchy
    simp only [← sum_sub_distrib]
    apply box_majorizes_sum; intro i _
    apply box_majorizes_sum; intro j _
    have err := box_majorizes_product_error (h i j).1 (h' (k-i) (l-j)).1
      (h i j).2 (h' (k-i) (l-j)).2
    have cancel (a b : Polynomial ℚ) : a+(b-a)=b := by abel
    simpa only [cancel] using err

theorem box_approx_triple {g r a u h s b v : BoxPolyPlane}
    (h₁ : BoxApproxPlane g r a u) (h₂ : BoxApproxPlane h s b v) :
    BoxApproxPlane (boxPolyCauchy (boxPolyCauchy g g) h)
      (boxPolyCauchy (boxPolyCauchy r r) s) (boxPolyCauchy (boxPolyCauchy a a) b)
      (boxPolyCauchy (boxPolyCauchy u u) v) :=
  box_approx_cauchy (box_approx_cauchy h₁ h₁) h₂

theorem box_prefix_rounding_bound {fpos fneg rpos rneg apos aneg upos uneg : BoxPolyPlane}
    (h₁ : BoxApproxPlane fpos rpos apos upos) (h₂ : BoxApproxPlane fneg rneg aneg uneg)
    (k l d : ℕ) :
    (∑ j ∈ range (d+1),
      |((fpos k l-fneg k l)-(rpos k l-rneg k l)).coeff j|) ≤
      (upos k l).eval 1+(uneg k l).eval 1-(apos k l).eval 1-(aneg k l).eval 1 := by
  have h := box_majorizes_sub (h₁ k l).2 (h₂ k l).2
  have he := box_majorant_bounds_prefix_mass h d
  rw [show (fpos k l-rpos k l)-(fneg k l-rneg k l) =
    (fpos k l-fneg k l)-(rpos k l-rneg k l) by ring] at he
  simpa [eval_add,eval_sub,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using he

end
end RefinedBMV.AllNCubic.Interior
