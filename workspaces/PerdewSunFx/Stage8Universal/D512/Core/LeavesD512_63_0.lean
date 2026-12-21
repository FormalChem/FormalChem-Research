import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base63_0 : Nat := baseWord 63 0
theorem init63_0 : initialOK (boxAt 63 0) (cachedGrid 63 0) base63_0 = true ∧
    basicTree 63 0 base63_0 = true := by
  have h : (initialOK (boxAt 63 0) (cachedGrid 63 0) base63_0 &&
      basicTree 63 0 base63_0) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_0 : Prepared 63 0 := Or.inr ⟨base63_0,init63_0⟩
def base63_1 : Nat := baseWord 63 1
theorem init63_1 : initialOK (boxAt 63 1) (cachedGrid 63 1) base63_1 = true ∧
    basicTree 63 1 base63_1 = true := by
  have h : (initialOK (boxAt 63 1) (cachedGrid 63 1) base63_1 &&
      basicTree 63 1 base63_1) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_1 : Prepared 63 1 := Or.inr ⟨base63_1,init63_1⟩
def base63_2 : Nat := baseWord 63 2
theorem init63_2 : initialOK (boxAt 63 2) (cachedGrid 63 2) base63_2 = true ∧
    basicTree 63 2 base63_2 = true := by
  have h : (initialOK (boxAt 63 2) (cachedGrid 63 2) base63_2 &&
      basicTree 63 2 base63_2) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_2 : Prepared 63 2 := Or.inr ⟨base63_2,init63_2⟩
def base63_3 : Nat := baseWord 63 3
theorem init63_3 : initialOK (boxAt 63 3) (cachedGrid 63 3) base63_3 = true ∧
    basicTree 63 3 base63_3 = true := by
  have h : (initialOK (boxAt 63 3) (cachedGrid 63 3) base63_3 &&
      basicTree 63 3 base63_3) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_3 : Prepared 63 3 := Or.inr ⟨base63_3,init63_3⟩
def base63_4 : Nat := baseWord 63 4
theorem init63_4 : initialOK (boxAt 63 4) (cachedGrid 63 4) base63_4 = true ∧
    basicTree 63 4 base63_4 = true := by
  have h : (initialOK (boxAt 63 4) (cachedGrid 63 4) base63_4 &&
      basicTree 63 4 base63_4) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_4 : Prepared 63 4 := Or.inr ⟨base63_4,init63_4⟩
def base63_5 : Nat := baseWord 63 5
theorem init63_5 : initialOK (boxAt 63 5) (cachedGrid 63 5) base63_5 = true ∧
    basicTree 63 5 base63_5 = true := by
  have h : (initialOK (boxAt 63 5) (cachedGrid 63 5) base63_5 &&
      basicTree 63 5 base63_5) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_5 : Prepared 63 5 := Or.inr ⟨base63_5,init63_5⟩
def base63_6 : Nat := baseWord 63 6
theorem init63_6 : initialOK (boxAt 63 6) (cachedGrid 63 6) base63_6 = true ∧
    basicTree 63 6 base63_6 = true := by
  have h : (initialOK (boxAt 63 6) (cachedGrid 63 6) base63_6 &&
      basicTree 63 6 base63_6) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_6 : Prepared 63 6 := Or.inr ⟨base63_6,init63_6⟩
def base63_7 : Nat := baseWord 63 7
theorem init63_7 : initialOK (boxAt 63 7) (cachedGrid 63 7) base63_7 = true ∧
    basicTree 63 7 base63_7 = true := by
  have h : (initialOK (boxAt 63 7) (cachedGrid 63 7) base63_7 &&
      basicTree 63 7 base63_7) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_7 : Prepared 63 7 := Or.inr ⟨base63_7,init63_7⟩
def base63_8 : Nat := baseWord 63 8
theorem init63_8 : initialOK (boxAt 63 8) (cachedGrid 63 8) base63_8 = true ∧
    basicTree 63 8 base63_8 = true := by
  have h : (initialOK (boxAt 63 8) (cachedGrid 63 8) base63_8 &&
      basicTree 63 8 base63_8) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_8 : Prepared 63 8 := Or.inr ⟨base63_8,init63_8⟩
def base63_9 : Nat := baseWord 63 9
theorem init63_9 : initialOK (boxAt 63 9) (cachedGrid 63 9) base63_9 = true ∧
    basicTree 63 9 base63_9 = true := by
  have h : (initialOK (boxAt 63 9) (cachedGrid 63 9) base63_9 &&
      basicTree 63 9 base63_9) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_9 : Prepared 63 9 := Or.inr ⟨base63_9,init63_9⟩
def base63_10 : Nat := baseWord 63 10
theorem init63_10 : initialOK (boxAt 63 10) (cachedGrid 63 10) base63_10 = true ∧
    basicTree 63 10 base63_10 = true := by
  have h : (initialOK (boxAt 63 10) (cachedGrid 63 10) base63_10 &&
      basicTree 63 10 base63_10) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_10 : Prepared 63 10 := Or.inr ⟨base63_10,init63_10⟩
def base63_11 : Nat := baseWord 63 11
theorem init63_11 : initialOK (boxAt 63 11) (cachedGrid 63 11) base63_11 = true ∧
    basicTree 63 11 base63_11 = true := by
  have h : (initialOK (boxAt 63 11) (cachedGrid 63 11) base63_11 &&
      basicTree 63 11 base63_11) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_11 : Prepared 63 11 := Or.inr ⟨base63_11,init63_11⟩
def base63_12 : Nat := baseWord 63 12
theorem init63_12 : initialOK (boxAt 63 12) (cachedGrid 63 12) base63_12 = true ∧
    basicTree 63 12 base63_12 = true := by
  have h : (initialOK (boxAt 63 12) (cachedGrid 63 12) base63_12 &&
      basicTree 63 12 base63_12) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_12 : Prepared 63 12 := Or.inr ⟨base63_12,init63_12⟩
def base63_13 : Nat := baseWord 63 13
theorem init63_13 : initialOK (boxAt 63 13) (cachedGrid 63 13) base63_13 = true ∧
    basicTree 63 13 base63_13 = true := by
  have h : (initialOK (boxAt 63 13) (cachedGrid 63 13) base63_13 &&
      basicTree 63 13 base63_13) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_13 : Prepared 63 13 := Or.inr ⟨base63_13,init63_13⟩
def base63_14 : Nat := baseWord 63 14
theorem init63_14 : initialOK (boxAt 63 14) (cachedGrid 63 14) base63_14 = true ∧
    basicTree 63 14 base63_14 = true := by
  have h : (initialOK (boxAt 63 14) (cachedGrid 63 14) base63_14 &&
      basicTree 63 14 base63_14) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_14 : Prepared 63 14 := Or.inr ⟨base63_14,init63_14⟩
def base63_15 : Nat := baseWord 63 15
theorem init63_15 : initialOK (boxAt 63 15) (cachedGrid 63 15) base63_15 = true ∧
    basicTree 63 15 base63_15 = true := by
  have h : (initialOK (boxAt 63 15) (cachedGrid 63 15) base63_15 &&
      basicTree 63 15 base63_15) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_15 : Prepared 63 15 := Or.inr ⟨base63_15,init63_15⟩

end Stage8Universal.D512
