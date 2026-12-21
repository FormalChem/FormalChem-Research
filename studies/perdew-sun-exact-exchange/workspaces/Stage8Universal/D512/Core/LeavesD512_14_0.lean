import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base14_0 : Nat := baseWord 14 0
theorem init14_0 : initialOK (boxAt 14 0) (cachedGrid 14 0) base14_0 = true ∧
    basicTree 14 0 base14_0 = true := by
  have h : (initialOK (boxAt 14 0) (cachedGrid 14 0) base14_0 &&
      basicTree 14 0 base14_0) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_0 : Prepared 14 0 := Or.inr ⟨base14_0,init14_0⟩
def base14_1 : Nat := baseWord 14 1
theorem init14_1 : initialOK (boxAt 14 1) (cachedGrid 14 1) base14_1 = true ∧
    basicTree 14 1 base14_1 = true := by
  have h : (initialOK (boxAt 14 1) (cachedGrid 14 1) base14_1 &&
      basicTree 14 1 base14_1) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_1 : Prepared 14 1 := Or.inr ⟨base14_1,init14_1⟩
def base14_2 : Nat := baseWord 14 2
theorem init14_2 : initialOK (boxAt 14 2) (cachedGrid 14 2) base14_2 = true ∧
    basicTree 14 2 base14_2 = true := by
  have h : (initialOK (boxAt 14 2) (cachedGrid 14 2) base14_2 &&
      basicTree 14 2 base14_2) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_2 : Prepared 14 2 := Or.inr ⟨base14_2,init14_2⟩
def base14_3 : Nat := baseWord 14 3
theorem init14_3 : initialOK (boxAt 14 3) (cachedGrid 14 3) base14_3 = true ∧
    basicTree 14 3 base14_3 = true := by
  have h : (initialOK (boxAt 14 3) (cachedGrid 14 3) base14_3 &&
      basicTree 14 3 base14_3) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_3 : Prepared 14 3 := Or.inr ⟨base14_3,init14_3⟩
def base14_4 : Nat := baseWord 14 4
theorem init14_4 : initialOK (boxAt 14 4) (cachedGrid 14 4) base14_4 = true ∧
    basicTree 14 4 base14_4 = true := by
  have h : (initialOK (boxAt 14 4) (cachedGrid 14 4) base14_4 &&
      basicTree 14 4 base14_4) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_4 : Prepared 14 4 := Or.inr ⟨base14_4,init14_4⟩
def base14_5 : Nat := baseWord 14 5
theorem init14_5 : initialOK (boxAt 14 5) (cachedGrid 14 5) base14_5 = true ∧
    basicTree 14 5 base14_5 = true := by
  have h : (initialOK (boxAt 14 5) (cachedGrid 14 5) base14_5 &&
      basicTree 14 5 base14_5) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_5 : Prepared 14 5 := Or.inr ⟨base14_5,init14_5⟩
def base14_6 : Nat := baseWord 14 6
theorem init14_6 : initialOK (boxAt 14 6) (cachedGrid 14 6) base14_6 = true ∧
    basicTree 14 6 base14_6 = true := by
  have h : (initialOK (boxAt 14 6) (cachedGrid 14 6) base14_6 &&
      basicTree 14 6 base14_6) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_6 : Prepared 14 6 := Or.inr ⟨base14_6,init14_6⟩
def base14_7 : Nat := baseWord 14 7
theorem init14_7 : initialOK (boxAt 14 7) (cachedGrid 14 7) base14_7 = true ∧
    basicTree 14 7 base14_7 = true := by
  have h : (initialOK (boxAt 14 7) (cachedGrid 14 7) base14_7 &&
      basicTree 14 7 base14_7) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_7 : Prepared 14 7 := Or.inr ⟨base14_7,init14_7⟩
def base14_8 : Nat := baseWord 14 8
theorem init14_8 : initialOK (boxAt 14 8) (cachedGrid 14 8) base14_8 = true ∧
    basicTree 14 8 base14_8 = true := by
  have h : (initialOK (boxAt 14 8) (cachedGrid 14 8) base14_8 &&
      basicTree 14 8 base14_8) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_8 : Prepared 14 8 := Or.inr ⟨base14_8,init14_8⟩
def base14_9 : Nat := baseWord 14 9
theorem init14_9 : initialOK (boxAt 14 9) (cachedGrid 14 9) base14_9 = true ∧
    basicTree 14 9 base14_9 = true := by
  have h : (initialOK (boxAt 14 9) (cachedGrid 14 9) base14_9 &&
      basicTree 14 9 base14_9) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_9 : Prepared 14 9 := Or.inr ⟨base14_9,init14_9⟩
def base14_10 : Nat := baseWord 14 10
theorem init14_10 : initialOK (boxAt 14 10) (cachedGrid 14 10) base14_10 = true ∧
    basicTree 14 10 base14_10 = true := by
  have h : (initialOK (boxAt 14 10) (cachedGrid 14 10) base14_10 &&
      basicTree 14 10 base14_10) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_10 : Prepared 14 10 := Or.inr ⟨base14_10,init14_10⟩
def base14_11 : Nat := baseWord 14 11
theorem init14_11 : initialOK (boxAt 14 11) (cachedGrid 14 11) base14_11 = true ∧
    basicTree 14 11 base14_11 = true := by
  have h : (initialOK (boxAt 14 11) (cachedGrid 14 11) base14_11 &&
      basicTree 14 11 base14_11) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_11 : Prepared 14 11 := Or.inr ⟨base14_11,init14_11⟩
def base14_12 : Nat := baseWord 14 12
theorem init14_12 : initialOK (boxAt 14 12) (cachedGrid 14 12) base14_12 = true ∧
    basicTree 14 12 base14_12 = true := by
  have h : (initialOK (boxAt 14 12) (cachedGrid 14 12) base14_12 &&
      basicTree 14 12 base14_12) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_12 : Prepared 14 12 := Or.inr ⟨base14_12,init14_12⟩
def base14_13 : Nat := baseWord 14 13
theorem init14_13 : initialOK (boxAt 14 13) (cachedGrid 14 13) base14_13 = true ∧
    basicTree 14 13 base14_13 = true := by
  have h : (initialOK (boxAt 14 13) (cachedGrid 14 13) base14_13 &&
      basicTree 14 13 base14_13) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_13 : Prepared 14 13 := Or.inr ⟨base14_13,init14_13⟩
def base14_14 : Nat := baseWord 14 14
theorem init14_14 : initialOK (boxAt 14 14) (cachedGrid 14 14) base14_14 = true ∧
    basicTree 14 14 base14_14 = true := by
  have h : (initialOK (boxAt 14 14) (cachedGrid 14 14) base14_14 &&
      basicTree 14 14 base14_14) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_14 : Prepared 14 14 := Or.inr ⟨base14_14,init14_14⟩
def base14_15 : Nat := baseWord 14 15
theorem init14_15 : initialOK (boxAt 14 15) (cachedGrid 14 15) base14_15 = true ∧
    basicTree 14 15 base14_15 = true := by
  have h : (initialOK (boxAt 14 15) (cachedGrid 14 15) base14_15 &&
      basicTree 14 15 base14_15) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_15 : Prepared 14 15 := Or.inr ⟨base14_15,init14_15⟩

end Stage8Universal.D512
