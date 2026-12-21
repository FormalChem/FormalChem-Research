import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base76_0 : Nat := baseWord 76 0
theorem init76_0 : initialOK (boxAt 76 0) (cachedGrid 76 0) base76_0 = true ∧
    basicTree 76 0 base76_0 = true := by
  have h : (initialOK (boxAt 76 0) (cachedGrid 76 0) base76_0 &&
      basicTree 76 0 base76_0) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_0 : Prepared 76 0 := Or.inr ⟨base76_0,init76_0⟩
def base76_1 : Nat := baseWord 76 1
theorem init76_1 : initialOK (boxAt 76 1) (cachedGrid 76 1) base76_1 = true ∧
    basicTree 76 1 base76_1 = true := by
  have h : (initialOK (boxAt 76 1) (cachedGrid 76 1) base76_1 &&
      basicTree 76 1 base76_1) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_1 : Prepared 76 1 := Or.inr ⟨base76_1,init76_1⟩
def base76_2 : Nat := baseWord 76 2
theorem init76_2 : initialOK (boxAt 76 2) (cachedGrid 76 2) base76_2 = true ∧
    basicTree 76 2 base76_2 = true := by
  have h : (initialOK (boxAt 76 2) (cachedGrid 76 2) base76_2 &&
      basicTree 76 2 base76_2) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_2 : Prepared 76 2 := Or.inr ⟨base76_2,init76_2⟩
def base76_3 : Nat := baseWord 76 3
theorem init76_3 : initialOK (boxAt 76 3) (cachedGrid 76 3) base76_3 = true ∧
    basicTree 76 3 base76_3 = true := by
  have h : (initialOK (boxAt 76 3) (cachedGrid 76 3) base76_3 &&
      basicTree 76 3 base76_3) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_3 : Prepared 76 3 := Or.inr ⟨base76_3,init76_3⟩
def base76_4 : Nat := baseWord 76 4
theorem init76_4 : initialOK (boxAt 76 4) (cachedGrid 76 4) base76_4 = true ∧
    basicTree 76 4 base76_4 = true := by
  have h : (initialOK (boxAt 76 4) (cachedGrid 76 4) base76_4 &&
      basicTree 76 4 base76_4) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_4 : Prepared 76 4 := Or.inr ⟨base76_4,init76_4⟩
def base76_5 : Nat := baseWord 76 5
theorem init76_5 : initialOK (boxAt 76 5) (cachedGrid 76 5) base76_5 = true ∧
    basicTree 76 5 base76_5 = true := by
  have h : (initialOK (boxAt 76 5) (cachedGrid 76 5) base76_5 &&
      basicTree 76 5 base76_5) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_5 : Prepared 76 5 := Or.inr ⟨base76_5,init76_5⟩
def base76_6 : Nat := baseWord 76 6
theorem init76_6 : initialOK (boxAt 76 6) (cachedGrid 76 6) base76_6 = true ∧
    basicTree 76 6 base76_6 = true := by
  have h : (initialOK (boxAt 76 6) (cachedGrid 76 6) base76_6 &&
      basicTree 76 6 base76_6) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_6 : Prepared 76 6 := Or.inr ⟨base76_6,init76_6⟩
def base76_7 : Nat := baseWord 76 7
theorem init76_7 : initialOK (boxAt 76 7) (cachedGrid 76 7) base76_7 = true ∧
    basicTree 76 7 base76_7 = true := by
  have h : (initialOK (boxAt 76 7) (cachedGrid 76 7) base76_7 &&
      basicTree 76 7 base76_7) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_7 : Prepared 76 7 := Or.inr ⟨base76_7,init76_7⟩
def base76_8 : Nat := baseWord 76 8
theorem init76_8 : initialOK (boxAt 76 8) (cachedGrid 76 8) base76_8 = true ∧
    basicTree 76 8 base76_8 = true := by
  have h : (initialOK (boxAt 76 8) (cachedGrid 76 8) base76_8 &&
      basicTree 76 8 base76_8) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_8 : Prepared 76 8 := Or.inr ⟨base76_8,init76_8⟩
def base76_9 : Nat := baseWord 76 9
theorem init76_9 : initialOK (boxAt 76 9) (cachedGrid 76 9) base76_9 = true ∧
    basicTree 76 9 base76_9 = true := by
  have h : (initialOK (boxAt 76 9) (cachedGrid 76 9) base76_9 &&
      basicTree 76 9 base76_9) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_9 : Prepared 76 9 := Or.inr ⟨base76_9,init76_9⟩
def base76_10 : Nat := baseWord 76 10
theorem init76_10 : initialOK (boxAt 76 10) (cachedGrid 76 10) base76_10 = true ∧
    basicTree 76 10 base76_10 = true := by
  have h : (initialOK (boxAt 76 10) (cachedGrid 76 10) base76_10 &&
      basicTree 76 10 base76_10) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_10 : Prepared 76 10 := Or.inr ⟨base76_10,init76_10⟩
def base76_11 : Nat := baseWord 76 11
theorem init76_11 : initialOK (boxAt 76 11) (cachedGrid 76 11) base76_11 = true ∧
    basicTree 76 11 base76_11 = true := by
  have h : (initialOK (boxAt 76 11) (cachedGrid 76 11) base76_11 &&
      basicTree 76 11 base76_11) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_11 : Prepared 76 11 := Or.inr ⟨base76_11,init76_11⟩
def base76_12 : Nat := baseWord 76 12
theorem init76_12 : initialOK (boxAt 76 12) (cachedGrid 76 12) base76_12 = true ∧
    basicTree 76 12 base76_12 = true := by
  have h : (initialOK (boxAt 76 12) (cachedGrid 76 12) base76_12 &&
      basicTree 76 12 base76_12) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_12 : Prepared 76 12 := Or.inr ⟨base76_12,init76_12⟩
def base76_13 : Nat := baseWord 76 13
theorem init76_13 : initialOK (boxAt 76 13) (cachedGrid 76 13) base76_13 = true ∧
    basicTree 76 13 base76_13 = true := by
  have h : (initialOK (boxAt 76 13) (cachedGrid 76 13) base76_13 &&
      basicTree 76 13 base76_13) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_13 : Prepared 76 13 := Or.inr ⟨base76_13,init76_13⟩
def base76_14 : Nat := baseWord 76 14
theorem init76_14 : initialOK (boxAt 76 14) (cachedGrid 76 14) base76_14 = true ∧
    basicTree 76 14 base76_14 = true := by
  have h : (initialOK (boxAt 76 14) (cachedGrid 76 14) base76_14 &&
      basicTree 76 14 base76_14) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_14 : Prepared 76 14 := Or.inr ⟨base76_14,init76_14⟩
def base76_15 : Nat := baseWord 76 15
theorem init76_15 : initialOK (boxAt 76 15) (cachedGrid 76 15) base76_15 = true ∧
    basicTree 76 15 base76_15 = true := by
  have h : (initialOK (boxAt 76 15) (cachedGrid 76 15) base76_15 &&
      basicTree 76 15 base76_15) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_15 : Prepared 76 15 := Or.inr ⟨base76_15,init76_15⟩

end Stage8Universal.D512
