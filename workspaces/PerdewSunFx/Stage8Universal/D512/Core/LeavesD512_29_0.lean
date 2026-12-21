import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base29_0 : Nat := baseWord 29 0
theorem init29_0 : initialOK (boxAt 29 0) (cachedGrid 29 0) base29_0 = true ∧
    basicTree 29 0 base29_0 = true := by
  have h : (initialOK (boxAt 29 0) (cachedGrid 29 0) base29_0 &&
      basicTree 29 0 base29_0) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_0 : Prepared 29 0 := Or.inr ⟨base29_0,init29_0⟩
def base29_1 : Nat := baseWord 29 1
theorem init29_1 : initialOK (boxAt 29 1) (cachedGrid 29 1) base29_1 = true ∧
    basicTree 29 1 base29_1 = true := by
  have h : (initialOK (boxAt 29 1) (cachedGrid 29 1) base29_1 &&
      basicTree 29 1 base29_1) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_1 : Prepared 29 1 := Or.inr ⟨base29_1,init29_1⟩
def base29_2 : Nat := baseWord 29 2
theorem init29_2 : initialOK (boxAt 29 2) (cachedGrid 29 2) base29_2 = true ∧
    basicTree 29 2 base29_2 = true := by
  have h : (initialOK (boxAt 29 2) (cachedGrid 29 2) base29_2 &&
      basicTree 29 2 base29_2) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_2 : Prepared 29 2 := Or.inr ⟨base29_2,init29_2⟩
def base29_3 : Nat := baseWord 29 3
theorem init29_3 : initialOK (boxAt 29 3) (cachedGrid 29 3) base29_3 = true ∧
    basicTree 29 3 base29_3 = true := by
  have h : (initialOK (boxAt 29 3) (cachedGrid 29 3) base29_3 &&
      basicTree 29 3 base29_3) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_3 : Prepared 29 3 := Or.inr ⟨base29_3,init29_3⟩
def base29_4 : Nat := baseWord 29 4
theorem init29_4 : initialOK (boxAt 29 4) (cachedGrid 29 4) base29_4 = true ∧
    basicTree 29 4 base29_4 = true := by
  have h : (initialOK (boxAt 29 4) (cachedGrid 29 4) base29_4 &&
      basicTree 29 4 base29_4) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_4 : Prepared 29 4 := Or.inr ⟨base29_4,init29_4⟩
def base29_5 : Nat := baseWord 29 5
theorem init29_5 : initialOK (boxAt 29 5) (cachedGrid 29 5) base29_5 = true ∧
    basicTree 29 5 base29_5 = true := by
  have h : (initialOK (boxAt 29 5) (cachedGrid 29 5) base29_5 &&
      basicTree 29 5 base29_5) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_5 : Prepared 29 5 := Or.inr ⟨base29_5,init29_5⟩
def base29_6 : Nat := baseWord 29 6
theorem init29_6 : initialOK (boxAt 29 6) (cachedGrid 29 6) base29_6 = true ∧
    basicTree 29 6 base29_6 = true := by
  have h : (initialOK (boxAt 29 6) (cachedGrid 29 6) base29_6 &&
      basicTree 29 6 base29_6) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_6 : Prepared 29 6 := Or.inr ⟨base29_6,init29_6⟩
def base29_7 : Nat := baseWord 29 7
theorem init29_7 : initialOK (boxAt 29 7) (cachedGrid 29 7) base29_7 = true ∧
    basicTree 29 7 base29_7 = true := by
  have h : (initialOK (boxAt 29 7) (cachedGrid 29 7) base29_7 &&
      basicTree 29 7 base29_7) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_7 : Prepared 29 7 := Or.inr ⟨base29_7,init29_7⟩
def base29_8 : Nat := baseWord 29 8
theorem init29_8 : initialOK (boxAt 29 8) (cachedGrid 29 8) base29_8 = true ∧
    basicTree 29 8 base29_8 = true := by
  have h : (initialOK (boxAt 29 8) (cachedGrid 29 8) base29_8 &&
      basicTree 29 8 base29_8) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_8 : Prepared 29 8 := Or.inr ⟨base29_8,init29_8⟩
def base29_9 : Nat := baseWord 29 9
theorem init29_9 : initialOK (boxAt 29 9) (cachedGrid 29 9) base29_9 = true ∧
    basicTree 29 9 base29_9 = true := by
  have h : (initialOK (boxAt 29 9) (cachedGrid 29 9) base29_9 &&
      basicTree 29 9 base29_9) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_9 : Prepared 29 9 := Or.inr ⟨base29_9,init29_9⟩
def base29_10 : Nat := baseWord 29 10
theorem init29_10 : initialOK (boxAt 29 10) (cachedGrid 29 10) base29_10 = true ∧
    basicTree 29 10 base29_10 = true := by
  have h : (initialOK (boxAt 29 10) (cachedGrid 29 10) base29_10 &&
      basicTree 29 10 base29_10) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_10 : Prepared 29 10 := Or.inr ⟨base29_10,init29_10⟩
def base29_11 : Nat := baseWord 29 11
theorem init29_11 : initialOK (boxAt 29 11) (cachedGrid 29 11) base29_11 = true ∧
    basicTree 29 11 base29_11 = true := by
  have h : (initialOK (boxAt 29 11) (cachedGrid 29 11) base29_11 &&
      basicTree 29 11 base29_11) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_11 : Prepared 29 11 := Or.inr ⟨base29_11,init29_11⟩
def base29_12 : Nat := baseWord 29 12
theorem init29_12 : initialOK (boxAt 29 12) (cachedGrid 29 12) base29_12 = true ∧
    basicTree 29 12 base29_12 = true := by
  have h : (initialOK (boxAt 29 12) (cachedGrid 29 12) base29_12 &&
      basicTree 29 12 base29_12) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_12 : Prepared 29 12 := Or.inr ⟨base29_12,init29_12⟩
def base29_13 : Nat := baseWord 29 13
theorem init29_13 : initialOK (boxAt 29 13) (cachedGrid 29 13) base29_13 = true ∧
    basicTree 29 13 base29_13 = true := by
  have h : (initialOK (boxAt 29 13) (cachedGrid 29 13) base29_13 &&
      basicTree 29 13 base29_13) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_13 : Prepared 29 13 := Or.inr ⟨base29_13,init29_13⟩
def base29_14 : Nat := baseWord 29 14
theorem init29_14 : initialOK (boxAt 29 14) (cachedGrid 29 14) base29_14 = true ∧
    basicTree 29 14 base29_14 = true := by
  have h : (initialOK (boxAt 29 14) (cachedGrid 29 14) base29_14 &&
      basicTree 29 14 base29_14) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_14 : Prepared 29 14 := Or.inr ⟨base29_14,init29_14⟩
def base29_15 : Nat := baseWord 29 15
theorem init29_15 : initialOK (boxAt 29 15) (cachedGrid 29 15) base29_15 = true ∧
    basicTree 29 15 base29_15 = true := by
  have h : (initialOK (boxAt 29 15) (cachedGrid 29 15) base29_15 &&
      basicTree 29 15 base29_15) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_15 : Prepared 29 15 := Or.inr ⟨base29_15,init29_15⟩

end Stage8Universal.D512
