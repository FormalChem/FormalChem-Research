import BoxUpperMatrix

namespace RefinedBMV.AllNCubic.Interior

def boxUpperBetaGroup (as : List BoxAxisIndex) (i : ℕ) :=
  as.filter fun a => a.beta==i

def boxUpperGroupSum (as : List BoxAxisIndex) (prec j : ℕ) : ℤ :=
  (as.map fun a => if a.q=j then boxUpperAtomWeight prec a else 0).sum

theorem box_upper_matrix_group (as : List BoxAxisIndex) (prec i j : ℕ) :
    boxUpperMatrixCell as prec i j=boxUpperGroupSum (boxUpperBetaGroup as i) prec j := by
  induction as with
  | nil => simp [boxUpperMatrixCell,boxUpperGroupSum,boxUpperBetaGroup]
  | cons a t ih =>
    simp only [boxUpperMatrixCell,boxUpperGroupSum,boxUpperBetaGroup] at ih ⊢
    by_cases h : a.beta=i <;> simp [h,ih]

end RefinedBMV.AllNCubic.Interior
