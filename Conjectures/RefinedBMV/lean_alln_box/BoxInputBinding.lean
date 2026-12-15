import BoxInputP
import BoxInputG
import BoxInputH
import BoxInputQ
import BoxAtomSeries

namespace RefinedBMV.AllNCubic.Interior
noncomputable section

/-- The four checked finite tables evaluate to the four physical factor
coefficients for every order. -/
theorem box_input_coefficients (k l : ℕ) (e : ℝ) (he : 0 < e) :
    evalRat (boxAtomsPoly boxInputG k l) (22*e) = evalRat (boxGExpr.poly k l) (22*e) ∧
    evalRat (boxAtomsPoly boxInputH k l) (22*e) = evalRat (boxHExpr.poly k l) (22*e) ∧
    evalRat (boxAtomsPoly boxInputP k l) (22*e) = evalRat (boxPExpr.poly k l) (22*e) ∧
    evalRat (boxAtomsPoly boxInputQ k l) (22*e) = evalRat (boxQExpr.poly k l) (22*e) := by
  refine ⟨box_atoms_poly_eq _ _ box_input_g _ _ _ he,box_atoms_poly_eq _ _ box_input_h _ _ _ he,
    ?_,box_atoms_poly_eq _ _ box_input_q _ _ _ he⟩
  have eqn := box_represents_unique (box_atoms_series boxInputP he) (boxPExpr.poly_represents he)
    (fun β q _ _ => box_input_p e β q)
  exact congrFun (congrFun eqn k) l

private theorem poly_eq_of_pos (p q : Polynomial ℚ)
    (h : ∀ e : ℝ, 0 < e → evalRat p (22*e) = evalRat q (22*e)) : p = q := by
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (Rat.cast_injective (α := ℝ))
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℝ)).mono
  intro x hx
  have H := h (x/22) (div_pos hx (by norm_num))
  rw [show 22*(x/22)=x by ring] at H
  simpa [Polynomial.eval_map,evalRat,Polynomial.aeval_def] using H

theorem box_input_polynomials (k l : ℕ) :
    boxAtomsPoly boxInputG k l = boxGExpr.poly k l ∧
    boxAtomsPoly boxInputH k l = boxHExpr.poly k l ∧
    boxAtomsPoly boxInputP k l = boxPExpr.poly k l ∧
    boxAtomsPoly boxInputQ k l = boxQExpr.poly k l := by
  exact ⟨poly_eq_of_pos _ _ (fun e he => (box_input_coefficients k l e he).1),
    poly_eq_of_pos _ _ (fun e he => (box_input_coefficients k l e he).2.1),
    poly_eq_of_pos _ _ (fun e he => (box_input_coefficients k l e he).2.2.1),
    poly_eq_of_pos _ _ (fun e he => (box_input_coefficients k l e he).2.2.2)⟩

end
end RefinedBMV.AllNCubic.Interior
