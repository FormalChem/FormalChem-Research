import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base59_0 : Nat := baseWord 59 0
theorem init59_0 : initialOK (boxAt 59 0) (cachedGrid 59 0) base59_0 = true ∧
    basicTree 59 0 base59_0 = true := by
  have h : (initialOK (boxAt 59 0) (cachedGrid 59 0) base59_0 &&
      basicTree 59 0 base59_0) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_0 : Prepared 59 0 := Or.inr ⟨base59_0,init59_0⟩
def base59_1 : Nat := baseWord 59 1
theorem init59_1 : initialOK (boxAt 59 1) (cachedGrid 59 1) base59_1 = true ∧
    basicTree 59 1 base59_1 = true := by
  have h : (initialOK (boxAt 59 1) (cachedGrid 59 1) base59_1 &&
      basicTree 59 1 base59_1) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_1 : Prepared 59 1 := Or.inr ⟨base59_1,init59_1⟩
def base59_2 : Nat := baseWord 59 2
theorem init59_2 : initialOK (boxAt 59 2) (cachedGrid 59 2) base59_2 = true ∧
    basicTree 59 2 base59_2 = true := by
  have h : (initialOK (boxAt 59 2) (cachedGrid 59 2) base59_2 &&
      basicTree 59 2 base59_2) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_2 : Prepared 59 2 := Or.inr ⟨base59_2,init59_2⟩
def base59_3 : Nat := baseWord 59 3
theorem init59_3 : initialOK (boxAt 59 3) (cachedGrid 59 3) base59_3 = true ∧
    basicTree 59 3 base59_3 = true := by
  have h : (initialOK (boxAt 59 3) (cachedGrid 59 3) base59_3 &&
      basicTree 59 3 base59_3) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_3 : Prepared 59 3 := Or.inr ⟨base59_3,init59_3⟩
def base59_4 : Nat := baseWord 59 4
theorem init59_4 : initialOK (boxAt 59 4) (cachedGrid 59 4) base59_4 = true ∧
    basicTree 59 4 base59_4 = true := by
  have h : (initialOK (boxAt 59 4) (cachedGrid 59 4) base59_4 &&
      basicTree 59 4 base59_4) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_4 : Prepared 59 4 := Or.inr ⟨base59_4,init59_4⟩
def base59_5 : Nat := baseWord 59 5
theorem init59_5 : initialOK (boxAt 59 5) (cachedGrid 59 5) base59_5 = true ∧
    basicTree 59 5 base59_5 = true := by
  have h : (initialOK (boxAt 59 5) (cachedGrid 59 5) base59_5 &&
      basicTree 59 5 base59_5) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_5 : Prepared 59 5 := Or.inr ⟨base59_5,init59_5⟩
def base59_6 : Nat := baseWord 59 6
theorem init59_6 : initialOK (boxAt 59 6) (cachedGrid 59 6) base59_6 = true ∧
    basicTree 59 6 base59_6 = true := by
  have h : (initialOK (boxAt 59 6) (cachedGrid 59 6) base59_6 &&
      basicTree 59 6 base59_6) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_6 : Prepared 59 6 := Or.inr ⟨base59_6,init59_6⟩
def base59_7 : Nat := baseWord 59 7
theorem init59_7 : initialOK (boxAt 59 7) (cachedGrid 59 7) base59_7 = true ∧
    basicTree 59 7 base59_7 = true := by
  have h : (initialOK (boxAt 59 7) (cachedGrid 59 7) base59_7 &&
      basicTree 59 7 base59_7) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_7 : Prepared 59 7 := Or.inr ⟨base59_7,init59_7⟩
def base59_8 : Nat := baseWord 59 8
theorem init59_8 : initialOK (boxAt 59 8) (cachedGrid 59 8) base59_8 = true ∧
    basicTree 59 8 base59_8 = true := by
  have h : (initialOK (boxAt 59 8) (cachedGrid 59 8) base59_8 &&
      basicTree 59 8 base59_8) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_8 : Prepared 59 8 := Or.inr ⟨base59_8,init59_8⟩
def base59_9 : Nat := baseWord 59 9
theorem init59_9 : initialOK (boxAt 59 9) (cachedGrid 59 9) base59_9 = true ∧
    basicTree 59 9 base59_9 = true := by
  have h : (initialOK (boxAt 59 9) (cachedGrid 59 9) base59_9 &&
      basicTree 59 9 base59_9) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_9 : Prepared 59 9 := Or.inr ⟨base59_9,init59_9⟩
def base59_10 : Nat := baseWord 59 10
theorem init59_10 : initialOK (boxAt 59 10) (cachedGrid 59 10) base59_10 = true ∧
    basicTree 59 10 base59_10 = true := by
  have h : (initialOK (boxAt 59 10) (cachedGrid 59 10) base59_10 &&
      basicTree 59 10 base59_10) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_10 : Prepared 59 10 := Or.inr ⟨base59_10,init59_10⟩
def base59_11 : Nat := baseWord 59 11
theorem init59_11 : initialOK (boxAt 59 11) (cachedGrid 59 11) base59_11 = true ∧
    basicTree 59 11 base59_11 = true := by
  have h : (initialOK (boxAt 59 11) (cachedGrid 59 11) base59_11 &&
      basicTree 59 11 base59_11) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_11 : Prepared 59 11 := Or.inr ⟨base59_11,init59_11⟩
def base59_12 : Nat := baseWord 59 12
theorem init59_12 : initialOK (boxAt 59 12) (cachedGrid 59 12) base59_12 = true ∧
    basicTree 59 12 base59_12 = true := by
  have h : (initialOK (boxAt 59 12) (cachedGrid 59 12) base59_12 &&
      basicTree 59 12 base59_12) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_12 : Prepared 59 12 := Or.inr ⟨base59_12,init59_12⟩
def base59_13 : Nat := baseWord 59 13
theorem init59_13 : initialOK (boxAt 59 13) (cachedGrid 59 13) base59_13 = true ∧
    basicTree 59 13 base59_13 = true := by
  have h : (initialOK (boxAt 59 13) (cachedGrid 59 13) base59_13 &&
      basicTree 59 13 base59_13) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_13 : Prepared 59 13 := Or.inr ⟨base59_13,init59_13⟩
def base59_14 : Nat := baseWord 59 14
theorem init59_14 : initialOK (boxAt 59 14) (cachedGrid 59 14) base59_14 = true ∧
    basicTree 59 14 base59_14 = true := by
  have h : (initialOK (boxAt 59 14) (cachedGrid 59 14) base59_14 &&
      basicTree 59 14 base59_14) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_14 : Prepared 59 14 := Or.inr ⟨base59_14,init59_14⟩
def base59_15 : Nat := baseWord 59 15
theorem init59_15 : initialOK (boxAt 59 15) (cachedGrid 59 15) base59_15 = true ∧
    basicTree 59 15 base59_15 = true := by
  have h : (initialOK (boxAt 59 15) (cachedGrid 59 15) base59_15 &&
      basicTree 59 15 base59_15) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_15 : Prepared 59 15 := Or.inr ⟨base59_15,init59_15⟩

end Stage8Universal.D512
