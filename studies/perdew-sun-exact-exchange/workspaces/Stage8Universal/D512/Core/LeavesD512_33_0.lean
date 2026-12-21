import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base33_0 : Nat := baseWord 33 0
theorem init33_0 : initialOK (boxAt 33 0) (cachedGrid 33 0) base33_0 = true ∧
    basicTree 33 0 base33_0 = true := by
  have h : (initialOK (boxAt 33 0) (cachedGrid 33 0) base33_0 &&
      basicTree 33 0 base33_0) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_0 : Prepared 33 0 := Or.inr ⟨base33_0,init33_0⟩
def base33_1 : Nat := baseWord 33 1
theorem init33_1 : initialOK (boxAt 33 1) (cachedGrid 33 1) base33_1 = true ∧
    basicTree 33 1 base33_1 = true := by
  have h : (initialOK (boxAt 33 1) (cachedGrid 33 1) base33_1 &&
      basicTree 33 1 base33_1) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_1 : Prepared 33 1 := Or.inr ⟨base33_1,init33_1⟩
def base33_2 : Nat := baseWord 33 2
theorem init33_2 : initialOK (boxAt 33 2) (cachedGrid 33 2) base33_2 = true ∧
    basicTree 33 2 base33_2 = true := by
  have h : (initialOK (boxAt 33 2) (cachedGrid 33 2) base33_2 &&
      basicTree 33 2 base33_2) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_2 : Prepared 33 2 := Or.inr ⟨base33_2,init33_2⟩
def base33_3 : Nat := baseWord 33 3
theorem init33_3 : initialOK (boxAt 33 3) (cachedGrid 33 3) base33_3 = true ∧
    basicTree 33 3 base33_3 = true := by
  have h : (initialOK (boxAt 33 3) (cachedGrid 33 3) base33_3 &&
      basicTree 33 3 base33_3) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_3 : Prepared 33 3 := Or.inr ⟨base33_3,init33_3⟩
def base33_4 : Nat := baseWord 33 4
theorem init33_4 : initialOK (boxAt 33 4) (cachedGrid 33 4) base33_4 = true ∧
    basicTree 33 4 base33_4 = true := by
  have h : (initialOK (boxAt 33 4) (cachedGrid 33 4) base33_4 &&
      basicTree 33 4 base33_4) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_4 : Prepared 33 4 := Or.inr ⟨base33_4,init33_4⟩
def base33_5 : Nat := baseWord 33 5
theorem init33_5 : initialOK (boxAt 33 5) (cachedGrid 33 5) base33_5 = true ∧
    basicTree 33 5 base33_5 = true := by
  have h : (initialOK (boxAt 33 5) (cachedGrid 33 5) base33_5 &&
      basicTree 33 5 base33_5) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_5 : Prepared 33 5 := Or.inr ⟨base33_5,init33_5⟩
def base33_6 : Nat := baseWord 33 6
theorem init33_6 : initialOK (boxAt 33 6) (cachedGrid 33 6) base33_6 = true ∧
    basicTree 33 6 base33_6 = true := by
  have h : (initialOK (boxAt 33 6) (cachedGrid 33 6) base33_6 &&
      basicTree 33 6 base33_6) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_6 : Prepared 33 6 := Or.inr ⟨base33_6,init33_6⟩
def base33_7 : Nat := baseWord 33 7
theorem init33_7 : initialOK (boxAt 33 7) (cachedGrid 33 7) base33_7 = true ∧
    basicTree 33 7 base33_7 = true := by
  have h : (initialOK (boxAt 33 7) (cachedGrid 33 7) base33_7 &&
      basicTree 33 7 base33_7) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_7 : Prepared 33 7 := Or.inr ⟨base33_7,init33_7⟩
def base33_8 : Nat := baseWord 33 8
theorem init33_8 : initialOK (boxAt 33 8) (cachedGrid 33 8) base33_8 = true ∧
    basicTree 33 8 base33_8 = true := by
  have h : (initialOK (boxAt 33 8) (cachedGrid 33 8) base33_8 &&
      basicTree 33 8 base33_8) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_8 : Prepared 33 8 := Or.inr ⟨base33_8,init33_8⟩
def base33_9 : Nat := baseWord 33 9
theorem init33_9 : initialOK (boxAt 33 9) (cachedGrid 33 9) base33_9 = true ∧
    basicTree 33 9 base33_9 = true := by
  have h : (initialOK (boxAt 33 9) (cachedGrid 33 9) base33_9 &&
      basicTree 33 9 base33_9) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_9 : Prepared 33 9 := Or.inr ⟨base33_9,init33_9⟩
def base33_10 : Nat := baseWord 33 10
theorem init33_10 : initialOK (boxAt 33 10) (cachedGrid 33 10) base33_10 = true ∧
    basicTree 33 10 base33_10 = true := by
  have h : (initialOK (boxAt 33 10) (cachedGrid 33 10) base33_10 &&
      basicTree 33 10 base33_10) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_10 : Prepared 33 10 := Or.inr ⟨base33_10,init33_10⟩
def base33_11 : Nat := baseWord 33 11
theorem init33_11 : initialOK (boxAt 33 11) (cachedGrid 33 11) base33_11 = true ∧
    basicTree 33 11 base33_11 = true := by
  have h : (initialOK (boxAt 33 11) (cachedGrid 33 11) base33_11 &&
      basicTree 33 11 base33_11) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_11 : Prepared 33 11 := Or.inr ⟨base33_11,init33_11⟩
def base33_12 : Nat := baseWord 33 12
theorem init33_12 : initialOK (boxAt 33 12) (cachedGrid 33 12) base33_12 = true ∧
    basicTree 33 12 base33_12 = true := by
  have h : (initialOK (boxAt 33 12) (cachedGrid 33 12) base33_12 &&
      basicTree 33 12 base33_12) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_12 : Prepared 33 12 := Or.inr ⟨base33_12,init33_12⟩
def base33_13 : Nat := baseWord 33 13
theorem init33_13 : initialOK (boxAt 33 13) (cachedGrid 33 13) base33_13 = true ∧
    basicTree 33 13 base33_13 = true := by
  have h : (initialOK (boxAt 33 13) (cachedGrid 33 13) base33_13 &&
      basicTree 33 13 base33_13) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_13 : Prepared 33 13 := Or.inr ⟨base33_13,init33_13⟩
def base33_14 : Nat := baseWord 33 14
theorem init33_14 : initialOK (boxAt 33 14) (cachedGrid 33 14) base33_14 = true ∧
    basicTree 33 14 base33_14 = true := by
  have h : (initialOK (boxAt 33 14) (cachedGrid 33 14) base33_14 &&
      basicTree 33 14 base33_14) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_14 : Prepared 33 14 := Or.inr ⟨base33_14,init33_14⟩
def base33_15 : Nat := baseWord 33 15
theorem init33_15 : initialOK (boxAt 33 15) (cachedGrid 33 15) base33_15 = true ∧
    basicTree 33 15 base33_15 = true := by
  have h : (initialOK (boxAt 33 15) (cachedGrid 33 15) base33_15 &&
      basicTree 33 15 base33_15) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_15 : Prepared 33 15 := Or.inr ⟨base33_15,init33_15⟩

end Stage8Universal.D512
