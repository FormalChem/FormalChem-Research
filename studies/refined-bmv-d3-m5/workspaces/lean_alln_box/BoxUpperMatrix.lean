import BoxUpperData

namespace RefinedBMV.AllNCubic.Interior
open Finset

def boxUpperAtomWeight (prec : ℕ) (a : BoxAxisIndex) : ℤ :=
  boxCeilDiv (((2^prec:ℕ):ℤ)*|a.weight|) ((22^a.eps:ℕ):ℤ)

def boxUpperMatrixCell (t : List BoxAxisIndex) (prec i j : ℕ) : ℤ :=
  (t.map fun a => if a.beta=i ∧ a.q=j then boxUpperAtomWeight prec a else 0).sum

def boxUpperContract (m : Array (Array ℤ)) (b : Array ℤ) (n j : ℕ) : ℤ :=
  ∑ i ∈ range n, b[i]?.getD 0*((m[i]?.getD #[])[j]?.getD 0)

theorem box_upper_weight_matrix {s} (S : BoxIndexedSource s) (b : Array ℤ) (prec nb nq : ℕ)
    (m : Array (Array ℤ)) (bounds : ∀ a ∈ S.terms, a.beta<nb)
    (h : ∀ i : Fin nb, ∀ j : Fin nq, boxUpperMatrixCell S.terms prec i.val j.val=(m[i.val]?.getD #[])[j.val]?.getD 0)
    (j : Fin nq) : boxAtUpperWeight S b prec j.val = boxUpperContract m b nb j.val := by
  have H (t : List BoxAxisIndex) (ht : ∀ a ∈ t, a.beta<nb) :
      (t.map (fun a => if a.q=j.val then b[a.beta]?.getD 0*boxUpperAtomWeight prec a else 0)).sum =
      ∑ i ∈ range nb, b[i]?.getD 0*boxUpperMatrixCell t prec i j.val := by
    induction t with
    | nil => simp [boxUpperMatrixCell]
    | cons a t ih =>
      have hβ := ht a (by simp)
      simp only [List.map_cons,List.sum_cons,boxUpperMatrixCell,mul_add,sum_add_distrib] at ih ⊢
      rw [ih (fun z hz => ht z (by simp [hz]))]
      congr 1
      by_cases hq : a.q=j.val <;> simp [hq,mul_ite,hβ]
  refine (H S.terms bounds).trans ?_
  apply sum_congr rfl; intro i hi
  rw [h ⟨i,mem_range.mp hi⟩ j]

end RefinedBMV.AllNCubic.Interior
