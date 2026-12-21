import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base80_0 : Nat := baseWord 80 0
theorem init80_0 : initialOK (boxAt 80 0) (cachedGrid 80 0) base80_0 = true ∧
    basicTree 80 0 base80_0 = true := by
  have h : (initialOK (boxAt 80 0) (cachedGrid 80 0) base80_0 &&
      basicTree 80 0 base80_0) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_0 : Prepared 80 0 := Or.inr ⟨base80_0,init80_0⟩
def base80_1 : Nat := baseWord 80 1
theorem init80_1 : initialOK (boxAt 80 1) (cachedGrid 80 1) base80_1 = true ∧
    basicTree 80 1 base80_1 = true := by
  have h : (initialOK (boxAt 80 1) (cachedGrid 80 1) base80_1 &&
      basicTree 80 1 base80_1) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_1 : Prepared 80 1 := Or.inr ⟨base80_1,init80_1⟩
def base80_2 : Nat := baseWord 80 2
theorem init80_2 : initialOK (boxAt 80 2) (cachedGrid 80 2) base80_2 = true ∧
    basicTree 80 2 base80_2 = true := by
  have h : (initialOK (boxAt 80 2) (cachedGrid 80 2) base80_2 &&
      basicTree 80 2 base80_2) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_2 : Prepared 80 2 := Or.inr ⟨base80_2,init80_2⟩
def base80_3 : Nat := baseWord 80 3
theorem init80_3 : initialOK (boxAt 80 3) (cachedGrid 80 3) base80_3 = true ∧
    basicTree 80 3 base80_3 = true := by
  have h : (initialOK (boxAt 80 3) (cachedGrid 80 3) base80_3 &&
      basicTree 80 3 base80_3) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_3 : Prepared 80 3 := Or.inr ⟨base80_3,init80_3⟩
def base80_4 : Nat := baseWord 80 4
theorem init80_4 : initialOK (boxAt 80 4) (cachedGrid 80 4) base80_4 = true ∧
    basicTree 80 4 base80_4 = true := by
  have h : (initialOK (boxAt 80 4) (cachedGrid 80 4) base80_4 &&
      basicTree 80 4 base80_4) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_4 : Prepared 80 4 := Or.inr ⟨base80_4,init80_4⟩
def base80_5 : Nat := baseWord 80 5
theorem init80_5 : initialOK (boxAt 80 5) (cachedGrid 80 5) base80_5 = true ∧
    basicTree 80 5 base80_5 = true := by
  have h : (initialOK (boxAt 80 5) (cachedGrid 80 5) base80_5 &&
      basicTree 80 5 base80_5) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_5 : Prepared 80 5 := Or.inr ⟨base80_5,init80_5⟩
def base80_6 : Nat := baseWord 80 6
theorem init80_6 : initialOK (boxAt 80 6) (cachedGrid 80 6) base80_6 = true ∧
    basicTree 80 6 base80_6 = true := by
  have h : (initialOK (boxAt 80 6) (cachedGrid 80 6) base80_6 &&
      basicTree 80 6 base80_6) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_6 : Prepared 80 6 := Or.inr ⟨base80_6,init80_6⟩
def base80_7 : Nat := baseWord 80 7
theorem init80_7 : initialOK (boxAt 80 7) (cachedGrid 80 7) base80_7 = true ∧
    basicTree 80 7 base80_7 = true := by
  have h : (initialOK (boxAt 80 7) (cachedGrid 80 7) base80_7 &&
      basicTree 80 7 base80_7) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_7 : Prepared 80 7 := Or.inr ⟨base80_7,init80_7⟩
def base80_8 : Nat := baseWord 80 8
theorem init80_8 : initialOK (boxAt 80 8) (cachedGrid 80 8) base80_8 = true ∧
    basicTree 80 8 base80_8 = true := by
  have h : (initialOK (boxAt 80 8) (cachedGrid 80 8) base80_8 &&
      basicTree 80 8 base80_8) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_8 : Prepared 80 8 := Or.inr ⟨base80_8,init80_8⟩
def base80_9 : Nat := baseWord 80 9
theorem init80_9 : initialOK (boxAt 80 9) (cachedGrid 80 9) base80_9 = true ∧
    basicTree 80 9 base80_9 = true := by
  have h : (initialOK (boxAt 80 9) (cachedGrid 80 9) base80_9 &&
      basicTree 80 9 base80_9) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_9 : Prepared 80 9 := Or.inr ⟨base80_9,init80_9⟩
def base80_10 : Nat := baseWord 80 10
theorem init80_10 : initialOK (boxAt 80 10) (cachedGrid 80 10) base80_10 = true ∧
    basicTree 80 10 base80_10 = true := by
  have h : (initialOK (boxAt 80 10) (cachedGrid 80 10) base80_10 &&
      basicTree 80 10 base80_10) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_10 : Prepared 80 10 := Or.inr ⟨base80_10,init80_10⟩
def base80_11 : Nat := baseWord 80 11
theorem init80_11 : initialOK (boxAt 80 11) (cachedGrid 80 11) base80_11 = true ∧
    basicTree 80 11 base80_11 = true := by
  have h : (initialOK (boxAt 80 11) (cachedGrid 80 11) base80_11 &&
      basicTree 80 11 base80_11) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_11 : Prepared 80 11 := Or.inr ⟨base80_11,init80_11⟩
def base80_12 : Nat := baseWord 80 12
theorem init80_12 : initialOK (boxAt 80 12) (cachedGrid 80 12) base80_12 = true ∧
    basicTree 80 12 base80_12 = true := by
  have h : (initialOK (boxAt 80 12) (cachedGrid 80 12) base80_12 &&
      basicTree 80 12 base80_12) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_12 : Prepared 80 12 := Or.inr ⟨base80_12,init80_12⟩
def base80_13 : Nat := baseWord 80 13
theorem init80_13 : initialOK (boxAt 80 13) (cachedGrid 80 13) base80_13 = true ∧
    basicTree 80 13 base80_13 = true := by
  have h : (initialOK (boxAt 80 13) (cachedGrid 80 13) base80_13 &&
      basicTree 80 13 base80_13) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_13 : Prepared 80 13 := Or.inr ⟨base80_13,init80_13⟩
def base80_14 : Nat := baseWord 80 14
theorem init80_14 : initialOK (boxAt 80 14) (cachedGrid 80 14) base80_14 = true ∧
    basicTree 80 14 base80_14 = true := by
  have h : (initialOK (boxAt 80 14) (cachedGrid 80 14) base80_14 &&
      basicTree 80 14 base80_14) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_14 : Prepared 80 14 := Or.inr ⟨base80_14,init80_14⟩
def base80_15 : Nat := baseWord 80 15
theorem init80_15 : initialOK (boxAt 80 15) (cachedGrid 80 15) base80_15 = true ∧
    basicTree 80 15 base80_15 = true := by
  have h : (initialOK (boxAt 80 15) (cachedGrid 80 15) base80_15 &&
      basicTree 80 15 base80_15) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_15 : Prepared 80 15 := Or.inr ⟨base80_15,init80_15⟩

end Stage8Universal.D512
