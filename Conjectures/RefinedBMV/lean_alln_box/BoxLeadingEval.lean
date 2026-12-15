import BoxLeadingRow
import BoxSharpDegree
import BoxJetRows

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

theorem box_outer_eval_input (s : List BoxAtom) (b : ℤ) (kb lb d stride k : ℕ) :
    boxOuterEval stride b (boxOuterInput s kb lb d k) = boxEvalRaw s b stride kb lb k d := by
  change (boxFlatten stride (boxOuterInput s kb lb d k)).eval b = _
  rw [box_flat_input]; exact box_source_poly_eval ..

private theorem hom_first {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (a h : ℕ → R) (m n : ℕ)
    (ha : ∀ i<m, f (a i)=0) (hh : ∀ i<n, f (h i)=0) :
    f (boxLineTriple a h (m+m+n)) = f (a m)*f (a m)*f (h n) := by
  simp only [boxLineTriple,box_line_map]
  exact box_triple_first ha hh

theorem box_leading_eval (b : ℤ) (kb lb d stride : ℕ)
    (hg : ∀ i<7, boxEvalRaw boxInputG b stride kb lb i d = 0)
    (hh : ∀ i<4, boxEvalRaw boxInputH b stride kb lb i d = 0)
    (hp : ∀ i<9, boxEvalRaw boxInputP b stride kb lb i d = 0) :
    boxOuterEval stride b (boxFullOuter kb lb d 18) =
      (boxEvalRaw boxInputG b stride kb lb 7 d)^2*boxEvalRaw boxInputH b stride kb lb 4 d -
      (boxEvalRaw boxInputP b stride kb lb 9 d)^2*boxEvalRaw boxInputQ b stride kb lb 0 d := by
  let f := boxOuterEval stride b
  have z (s : List BoxAtom) (m : ℕ) (h : ∀ i<m, boxEvalRaw s b stride kb lb i d = 0) :
      ∀ i<m, f (boxOuterInput s kb lb d i)=0 :=
    fun i hi => (box_outer_eval_input s b kb lb d stride i).trans (h i hi)
  have A := hom_first f (boxOuterInput boxInputG kb lb d) (boxOuterInput boxInputH kb lb d) 7 4
    (z _ _ hg) (z _ _ hh)
  have B := hom_first f (boxOuterInput boxInputP kb lb d) (boxOuterInput boxInputQ kb lb d) 9 0
    (z _ _ hp) (fun i hi => (Nat.not_lt_zero i hi).elim)
  change f (_-_) = _
  rw [map_sub,A,B]
  simp [f,box_outer_eval_input,pow_two]

end
end RefinedBMV.AllNCubic.Interior
