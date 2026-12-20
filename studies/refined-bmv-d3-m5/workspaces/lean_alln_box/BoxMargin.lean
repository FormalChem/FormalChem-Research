import BoxTruncation
import BoxRemainder
import BoxPhysical

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

/-- Join the independently checked signed Taylor prefix, upward mass and
downward retained majorant, in the common integer scale of the tile. -/
theorem box_margin_sound (d : ℕ) (f m low : Polynomial ℚ) (r : BoxIntegerJet)
    (hm : BoxMajorizes m f) (hl : BoxUnder low m)
    (rounding upper : ℚ) (hr : ∑ j ∈ range (d+1), |f.coeff j-(r.atDegree j:ℚ)| ≤ rounding)
    (hu : m.eval 1 ≤ upper)
    (herr : rounding + upper - (∑ j ∈ range (d+1), low.coeff j) ≤ (r.err:ℚ))
    (hcheck : r.signCheck d = true) (e : ℝ) (he : InRange 22 e) :
    0 < evalRat f (22*e) := by
  let t := f.natDegree+m.natDegree+1
  have hf : f.natDegree < d+1+t := by dsimp [t]; omega
  have hM : m.natDegree < d+1+t := by dsimp [t]; omega
  have hmass : ∑ i ∈ range (d+1+t), m.coeff i ≤ upper := by
    simpa [eval_eq_sum_range' hM] using hu
  have hlow : ∑ i ∈ range (d+1), low.coeff i ≤ ∑ i ∈ range (d+1), m.coeff i :=
    sum_le_sum fun i _ => (hl i).2
  have hx : 0 ≤ 22*e := by positivity [he.1]
  have hx' : 22*e ≤ 1 := by linarith [he.2]
  have H := box_remainder_from_majorant d t (fun i => (f.coeff i:ℝ)) (fun i => (m.coeff i:ℝ))
    (fun i => (r.atDegree i:ℝ)) (22*e) (rounding:ℝ) (upper:ℝ)
    ((∑ j ∈ range (d+1), low.coeff j : ℚ):ℝ) hx hx'
    (fun i _ => by exact_mod_cast hm i) (by exact_mod_cast hmass) (by exact_mod_cast hlow)
    (by exact_mod_cast hr)
  apply box_integer_sign_pos r d hcheck he
  have hnum : (rounding:ℝ)+upper-((∑ j ∈ range (d+1), low.coeff j : ℚ):ℝ) ≤ r.err := by
    exact_mod_cast herr
  have heval : evalRat f (22*e) = ∑ i ∈ range (d+1+t), (f.coeff i:ℝ)*(22*e)^i :=
    Polynomial.eval₂_eq_sum_range' _ hf _
  linarith only [heval,H,hnum]

theorem box_scaled_coeff_pos {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    (K L : ℕ) (s : ℚ) (hs : 0 < s) (e : ℝ) (he : InRange 22 e)
    (h : 0 < evalRat (C s * boxExactPoly K L) (22*e)) : 0 < coeff univ term 20 4 K L e := by
  rw [box_physical_coeff term hrep e he K L]
  apply mul_pos (by positivity)
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  change 0 < (aeval (22*e)) (C s * _) at h
  rw [map_mul,aeval_C] at h
  exact pos_of_mul_pos_right h hp.le

end
end RefinedBMV.AllNCubic.Interior
