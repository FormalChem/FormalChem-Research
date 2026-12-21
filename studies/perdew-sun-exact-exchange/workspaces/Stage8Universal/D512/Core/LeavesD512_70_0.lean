import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base70_0 : Nat := baseWord 70 0
theorem init70_0 : initialOK (boxAt 70 0) (cachedGrid 70 0) base70_0 = true ∧
    basicTree 70 0 base70_0 = true := by
  have h : (initialOK (boxAt 70 0) (cachedGrid 70 0) base70_0 &&
      basicTree 70 0 base70_0) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_0 : Prepared 70 0 := Or.inr ⟨base70_0,init70_0⟩
def base70_1 : Nat := baseWord 70 1
theorem init70_1 : initialOK (boxAt 70 1) (cachedGrid 70 1) base70_1 = true ∧
    basicTree 70 1 base70_1 = true := by
  have h : (initialOK (boxAt 70 1) (cachedGrid 70 1) base70_1 &&
      basicTree 70 1 base70_1) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_1 : Prepared 70 1 := Or.inr ⟨base70_1,init70_1⟩
def base70_2 : Nat := baseWord 70 2
theorem init70_2 : initialOK (boxAt 70 2) (cachedGrid 70 2) base70_2 = true ∧
    basicTree 70 2 base70_2 = true := by
  have h : (initialOK (boxAt 70 2) (cachedGrid 70 2) base70_2 &&
      basicTree 70 2 base70_2) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_2 : Prepared 70 2 := Or.inr ⟨base70_2,init70_2⟩
def base70_3 : Nat := baseWord 70 3
theorem init70_3 : initialOK (boxAt 70 3) (cachedGrid 70 3) base70_3 = true ∧
    basicTree 70 3 base70_3 = true := by
  have h : (initialOK (boxAt 70 3) (cachedGrid 70 3) base70_3 &&
      basicTree 70 3 base70_3) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_3 : Prepared 70 3 := Or.inr ⟨base70_3,init70_3⟩
def base70_4 : Nat := baseWord 70 4
theorem init70_4 : initialOK (boxAt 70 4) (cachedGrid 70 4) base70_4 = true ∧
    basicTree 70 4 base70_4 = true := by
  have h : (initialOK (boxAt 70 4) (cachedGrid 70 4) base70_4 &&
      basicTree 70 4 base70_4) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_4 : Prepared 70 4 := Or.inr ⟨base70_4,init70_4⟩
def base70_5 : Nat := baseWord 70 5
theorem init70_5 : initialOK (boxAt 70 5) (cachedGrid 70 5) base70_5 = true ∧
    basicTree 70 5 base70_5 = true := by
  have h : (initialOK (boxAt 70 5) (cachedGrid 70 5) base70_5 &&
      basicTree 70 5 base70_5) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_5 : Prepared 70 5 := Or.inr ⟨base70_5,init70_5⟩
def base70_6 : Nat := baseWord 70 6
theorem init70_6 : initialOK (boxAt 70 6) (cachedGrid 70 6) base70_6 = true ∧
    basicTree 70 6 base70_6 = true := by
  have h : (initialOK (boxAt 70 6) (cachedGrid 70 6) base70_6 &&
      basicTree 70 6 base70_6) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_6 : Prepared 70 6 := Or.inr ⟨base70_6,init70_6⟩
def base70_7 : Nat := baseWord 70 7
theorem init70_7 : initialOK (boxAt 70 7) (cachedGrid 70 7) base70_7 = true ∧
    basicTree 70 7 base70_7 = true := by
  have h : (initialOK (boxAt 70 7) (cachedGrid 70 7) base70_7 &&
      basicTree 70 7 base70_7) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_7 : Prepared 70 7 := Or.inr ⟨base70_7,init70_7⟩
def base70_8 : Nat := baseWord 70 8
theorem init70_8 : initialOK (boxAt 70 8) (cachedGrid 70 8) base70_8 = true ∧
    basicTree 70 8 base70_8 = true := by
  have h : (initialOK (boxAt 70 8) (cachedGrid 70 8) base70_8 &&
      basicTree 70 8 base70_8) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_8 : Prepared 70 8 := Or.inr ⟨base70_8,init70_8⟩
def base70_9 : Nat := baseWord 70 9
theorem init70_9 : initialOK (boxAt 70 9) (cachedGrid 70 9) base70_9 = true ∧
    basicTree 70 9 base70_9 = true := by
  have h : (initialOK (boxAt 70 9) (cachedGrid 70 9) base70_9 &&
      basicTree 70 9 base70_9) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_9 : Prepared 70 9 := Or.inr ⟨base70_9,init70_9⟩
def base70_10 : Nat := baseWord 70 10
theorem init70_10 : initialOK (boxAt 70 10) (cachedGrid 70 10) base70_10 = true ∧
    basicTree 70 10 base70_10 = true := by
  have h : (initialOK (boxAt 70 10) (cachedGrid 70 10) base70_10 &&
      basicTree 70 10 base70_10) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_10 : Prepared 70 10 := Or.inr ⟨base70_10,init70_10⟩
def base70_11 : Nat := baseWord 70 11
theorem init70_11 : initialOK (boxAt 70 11) (cachedGrid 70 11) base70_11 = true ∧
    basicTree 70 11 base70_11 = true := by
  have h : (initialOK (boxAt 70 11) (cachedGrid 70 11) base70_11 &&
      basicTree 70 11 base70_11) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_11 : Prepared 70 11 := Or.inr ⟨base70_11,init70_11⟩
def base70_12 : Nat := baseWord 70 12
theorem init70_12 : initialOK (boxAt 70 12) (cachedGrid 70 12) base70_12 = true ∧
    basicTree 70 12 base70_12 = true := by
  have h : (initialOK (boxAt 70 12) (cachedGrid 70 12) base70_12 &&
      basicTree 70 12 base70_12) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_12 : Prepared 70 12 := Or.inr ⟨base70_12,init70_12⟩
def base70_13 : Nat := baseWord 70 13
theorem init70_13 : initialOK (boxAt 70 13) (cachedGrid 70 13) base70_13 = true ∧
    basicTree 70 13 base70_13 = true := by
  have h : (initialOK (boxAt 70 13) (cachedGrid 70 13) base70_13 &&
      basicTree 70 13 base70_13) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_13 : Prepared 70 13 := Or.inr ⟨base70_13,init70_13⟩
def base70_14 : Nat := baseWord 70 14
theorem init70_14 : initialOK (boxAt 70 14) (cachedGrid 70 14) base70_14 = true ∧
    basicTree 70 14 base70_14 = true := by
  have h : (initialOK (boxAt 70 14) (cachedGrid 70 14) base70_14 &&
      basicTree 70 14 base70_14) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_14 : Prepared 70 14 := Or.inr ⟨base70_14,init70_14⟩
def base70_15 : Nat := baseWord 70 15
theorem init70_15 : initialOK (boxAt 70 15) (cachedGrid 70 15) base70_15 = true ∧
    basicTree 70 15 base70_15 = true := by
  have h : (initialOK (boxAt 70 15) (cachedGrid 70 15) base70_15 &&
      basicTree 70 15 base70_15) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_15 : Prepared 70 15 := Or.inr ⟨base70_15,init70_15⟩

end Stage8Universal.D512
