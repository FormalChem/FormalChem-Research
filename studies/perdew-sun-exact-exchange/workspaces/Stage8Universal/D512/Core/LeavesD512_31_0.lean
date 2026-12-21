import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base31_0 : Nat := baseWord 31 0
theorem init31_0 : initialOK (boxAt 31 0) (cachedGrid 31 0) base31_0 = true ∧
    basicTree 31 0 base31_0 = true := by
  have h : (initialOK (boxAt 31 0) (cachedGrid 31 0) base31_0 &&
      basicTree 31 0 base31_0) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_0 : Prepared 31 0 := Or.inr ⟨base31_0,init31_0⟩
def base31_1 : Nat := baseWord 31 1
theorem init31_1 : initialOK (boxAt 31 1) (cachedGrid 31 1) base31_1 = true ∧
    basicTree 31 1 base31_1 = true := by
  have h : (initialOK (boxAt 31 1) (cachedGrid 31 1) base31_1 &&
      basicTree 31 1 base31_1) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_1 : Prepared 31 1 := Or.inr ⟨base31_1,init31_1⟩
def base31_2 : Nat := baseWord 31 2
theorem init31_2 : initialOK (boxAt 31 2) (cachedGrid 31 2) base31_2 = true ∧
    basicTree 31 2 base31_2 = true := by
  have h : (initialOK (boxAt 31 2) (cachedGrid 31 2) base31_2 &&
      basicTree 31 2 base31_2) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_2 : Prepared 31 2 := Or.inr ⟨base31_2,init31_2⟩
def base31_3 : Nat := baseWord 31 3
theorem init31_3 : initialOK (boxAt 31 3) (cachedGrid 31 3) base31_3 = true ∧
    basicTree 31 3 base31_3 = true := by
  have h : (initialOK (boxAt 31 3) (cachedGrid 31 3) base31_3 &&
      basicTree 31 3 base31_3) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_3 : Prepared 31 3 := Or.inr ⟨base31_3,init31_3⟩
def base31_4 : Nat := baseWord 31 4
theorem init31_4 : initialOK (boxAt 31 4) (cachedGrid 31 4) base31_4 = true ∧
    basicTree 31 4 base31_4 = true := by
  have h : (initialOK (boxAt 31 4) (cachedGrid 31 4) base31_4 &&
      basicTree 31 4 base31_4) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_4 : Prepared 31 4 := Or.inr ⟨base31_4,init31_4⟩
def base31_5 : Nat := baseWord 31 5
theorem init31_5 : initialOK (boxAt 31 5) (cachedGrid 31 5) base31_5 = true ∧
    basicTree 31 5 base31_5 = true := by
  have h : (initialOK (boxAt 31 5) (cachedGrid 31 5) base31_5 &&
      basicTree 31 5 base31_5) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_5 : Prepared 31 5 := Or.inr ⟨base31_5,init31_5⟩
def base31_6 : Nat := baseWord 31 6
theorem init31_6 : initialOK (boxAt 31 6) (cachedGrid 31 6) base31_6 = true ∧
    basicTree 31 6 base31_6 = true := by
  have h : (initialOK (boxAt 31 6) (cachedGrid 31 6) base31_6 &&
      basicTree 31 6 base31_6) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_6 : Prepared 31 6 := Or.inr ⟨base31_6,init31_6⟩
def base31_7 : Nat := baseWord 31 7
theorem init31_7 : initialOK (boxAt 31 7) (cachedGrid 31 7) base31_7 = true ∧
    basicTree 31 7 base31_7 = true := by
  have h : (initialOK (boxAt 31 7) (cachedGrid 31 7) base31_7 &&
      basicTree 31 7 base31_7) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_7 : Prepared 31 7 := Or.inr ⟨base31_7,init31_7⟩
def base31_8 : Nat := baseWord 31 8
theorem init31_8 : initialOK (boxAt 31 8) (cachedGrid 31 8) base31_8 = true ∧
    basicTree 31 8 base31_8 = true := by
  have h : (initialOK (boxAt 31 8) (cachedGrid 31 8) base31_8 &&
      basicTree 31 8 base31_8) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_8 : Prepared 31 8 := Or.inr ⟨base31_8,init31_8⟩
def base31_9 : Nat := baseWord 31 9
theorem init31_9 : initialOK (boxAt 31 9) (cachedGrid 31 9) base31_9 = true ∧
    basicTree 31 9 base31_9 = true := by
  have h : (initialOK (boxAt 31 9) (cachedGrid 31 9) base31_9 &&
      basicTree 31 9 base31_9) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_9 : Prepared 31 9 := Or.inr ⟨base31_9,init31_9⟩
def base31_10 : Nat := baseWord 31 10
theorem init31_10 : initialOK (boxAt 31 10) (cachedGrid 31 10) base31_10 = true ∧
    basicTree 31 10 base31_10 = true := by
  have h : (initialOK (boxAt 31 10) (cachedGrid 31 10) base31_10 &&
      basicTree 31 10 base31_10) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_10 : Prepared 31 10 := Or.inr ⟨base31_10,init31_10⟩
def base31_11 : Nat := baseWord 31 11
theorem init31_11 : initialOK (boxAt 31 11) (cachedGrid 31 11) base31_11 = true ∧
    basicTree 31 11 base31_11 = true := by
  have h : (initialOK (boxAt 31 11) (cachedGrid 31 11) base31_11 &&
      basicTree 31 11 base31_11) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_11 : Prepared 31 11 := Or.inr ⟨base31_11,init31_11⟩
def base31_12 : Nat := baseWord 31 12
theorem init31_12 : initialOK (boxAt 31 12) (cachedGrid 31 12) base31_12 = true ∧
    basicTree 31 12 base31_12 = true := by
  have h : (initialOK (boxAt 31 12) (cachedGrid 31 12) base31_12 &&
      basicTree 31 12 base31_12) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_12 : Prepared 31 12 := Or.inr ⟨base31_12,init31_12⟩
def base31_13 : Nat := baseWord 31 13
theorem init31_13 : initialOK (boxAt 31 13) (cachedGrid 31 13) base31_13 = true ∧
    basicTree 31 13 base31_13 = true := by
  have h : (initialOK (boxAt 31 13) (cachedGrid 31 13) base31_13 &&
      basicTree 31 13 base31_13) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_13 : Prepared 31 13 := Or.inr ⟨base31_13,init31_13⟩
def base31_14 : Nat := baseWord 31 14
theorem init31_14 : initialOK (boxAt 31 14) (cachedGrid 31 14) base31_14 = true ∧
    basicTree 31 14 base31_14 = true := by
  have h : (initialOK (boxAt 31 14) (cachedGrid 31 14) base31_14 &&
      basicTree 31 14 base31_14) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_14 : Prepared 31 14 := Or.inr ⟨base31_14,init31_14⟩
def base31_15 : Nat := baseWord 31 15
theorem init31_15 : initialOK (boxAt 31 15) (cachedGrid 31 15) base31_15 = true ∧
    basicTree 31 15 base31_15 = true := by
  have h : (initialOK (boxAt 31 15) (cachedGrid 31 15) base31_15 &&
      basicTree 31 15 base31_15) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_15 : Prepared 31 15 := Or.inr ⟨base31_15,init31_15⟩

end Stage8Universal.D512
