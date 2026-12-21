import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_0 : Nat := baseWord 3 0
theorem init3_0 : initialOK (boxAt 3 0) (cachedGrid 3 0) base3_0 = true ∧
    basicTree 3 0 base3_0 = true := by
  have h : (initialOK (boxAt 3 0) (cachedGrid 3 0) base3_0 &&
      basicTree 3 0 base3_0) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_0 : Prepared 3 0 := Or.inr ⟨base3_0,init3_0⟩
def base3_1 : Nat := baseWord 3 1
theorem init3_1 : initialOK (boxAt 3 1) (cachedGrid 3 1) base3_1 = true ∧
    basicTree 3 1 base3_1 = true := by
  have h : (initialOK (boxAt 3 1) (cachedGrid 3 1) base3_1 &&
      basicTree 3 1 base3_1) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_1 : Prepared 3 1 := Or.inr ⟨base3_1,init3_1⟩
def base3_2 : Nat := baseWord 3 2
theorem init3_2 : initialOK (boxAt 3 2) (cachedGrid 3 2) base3_2 = true ∧
    basicTree 3 2 base3_2 = true := by
  have h : (initialOK (boxAt 3 2) (cachedGrid 3 2) base3_2 &&
      basicTree 3 2 base3_2) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_2 : Prepared 3 2 := Or.inr ⟨base3_2,init3_2⟩
def base3_3 : Nat := baseWord 3 3
theorem init3_3 : initialOK (boxAt 3 3) (cachedGrid 3 3) base3_3 = true ∧
    basicTree 3 3 base3_3 = true := by
  have h : (initialOK (boxAt 3 3) (cachedGrid 3 3) base3_3 &&
      basicTree 3 3 base3_3) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_3 : Prepared 3 3 := Or.inr ⟨base3_3,init3_3⟩
def base3_4 : Nat := baseWord 3 4
theorem init3_4 : initialOK (boxAt 3 4) (cachedGrid 3 4) base3_4 = true ∧
    basicTree 3 4 base3_4 = true := by
  have h : (initialOK (boxAt 3 4) (cachedGrid 3 4) base3_4 &&
      basicTree 3 4 base3_4) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_4 : Prepared 3 4 := Or.inr ⟨base3_4,init3_4⟩
def base3_5 : Nat := baseWord 3 5
theorem init3_5 : initialOK (boxAt 3 5) (cachedGrid 3 5) base3_5 = true ∧
    basicTree 3 5 base3_5 = true := by
  have h : (initialOK (boxAt 3 5) (cachedGrid 3 5) base3_5 &&
      basicTree 3 5 base3_5) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_5 : Prepared 3 5 := Or.inr ⟨base3_5,init3_5⟩
def base3_6 : Nat := baseWord 3 6
theorem init3_6 : initialOK (boxAt 3 6) (cachedGrid 3 6) base3_6 = true ∧
    basicTree 3 6 base3_6 = true := by
  have h : (initialOK (boxAt 3 6) (cachedGrid 3 6) base3_6 &&
      basicTree 3 6 base3_6) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_6 : Prepared 3 6 := Or.inr ⟨base3_6,init3_6⟩
def base3_7 : Nat := baseWord 3 7
theorem init3_7 : initialOK (boxAt 3 7) (cachedGrid 3 7) base3_7 = true ∧
    basicTree 3 7 base3_7 = true := by
  have h : (initialOK (boxAt 3 7) (cachedGrid 3 7) base3_7 &&
      basicTree 3 7 base3_7) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_7 : Prepared 3 7 := Or.inr ⟨base3_7,init3_7⟩
def base3_8 : Nat := baseWord 3 8
theorem init3_8 : initialOK (boxAt 3 8) (cachedGrid 3 8) base3_8 = true ∧
    basicTree 3 8 base3_8 = true := by
  have h : (initialOK (boxAt 3 8) (cachedGrid 3 8) base3_8 &&
      basicTree 3 8 base3_8) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_8 : Prepared 3 8 := Or.inr ⟨base3_8,init3_8⟩
def base3_9 : Nat := baseWord 3 9
theorem init3_9 : initialOK (boxAt 3 9) (cachedGrid 3 9) base3_9 = true ∧
    basicTree 3 9 base3_9 = true := by
  have h : (initialOK (boxAt 3 9) (cachedGrid 3 9) base3_9 &&
      basicTree 3 9 base3_9) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_9 : Prepared 3 9 := Or.inr ⟨base3_9,init3_9⟩
def base3_10 : Nat := baseWord 3 10
theorem init3_10 : initialOK (boxAt 3 10) (cachedGrid 3 10) base3_10 = true ∧
    basicTree 3 10 base3_10 = true := by
  have h : (initialOK (boxAt 3 10) (cachedGrid 3 10) base3_10 &&
      basicTree 3 10 base3_10) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_10 : Prepared 3 10 := Or.inr ⟨base3_10,init3_10⟩
def base3_11 : Nat := baseWord 3 11
theorem init3_11 : initialOK (boxAt 3 11) (cachedGrid 3 11) base3_11 = true ∧
    basicTree 3 11 base3_11 = true := by
  have h : (initialOK (boxAt 3 11) (cachedGrid 3 11) base3_11 &&
      basicTree 3 11 base3_11) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_11 : Prepared 3 11 := Or.inr ⟨base3_11,init3_11⟩
def base3_12 : Nat := baseWord 3 12
theorem init3_12 : initialOK (boxAt 3 12) (cachedGrid 3 12) base3_12 = true ∧
    basicTree 3 12 base3_12 = true := by
  have h : (initialOK (boxAt 3 12) (cachedGrid 3 12) base3_12 &&
      basicTree 3 12 base3_12) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_12 : Prepared 3 12 := Or.inr ⟨base3_12,init3_12⟩
def base3_13 : Nat := baseWord 3 13
theorem init3_13 : initialOK (boxAt 3 13) (cachedGrid 3 13) base3_13 = true ∧
    basicTree 3 13 base3_13 = true := by
  have h : (initialOK (boxAt 3 13) (cachedGrid 3 13) base3_13 &&
      basicTree 3 13 base3_13) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_13 : Prepared 3 13 := Or.inr ⟨base3_13,init3_13⟩
def base3_14 : Nat := baseWord 3 14
theorem init3_14 : initialOK (boxAt 3 14) (cachedGrid 3 14) base3_14 = true ∧
    basicTree 3 14 base3_14 = true := by
  have h : (initialOK (boxAt 3 14) (cachedGrid 3 14) base3_14 &&
      basicTree 3 14 base3_14) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_14 : Prepared 3 14 := Or.inr ⟨base3_14,init3_14⟩
def base3_15 : Nat := baseWord 3 15
theorem init3_15 : initialOK (boxAt 3 15) (cachedGrid 3 15) base3_15 = true ∧
    basicTree 3 15 base3_15 = true := by
  have h : (initialOK (boxAt 3 15) (cachedGrid 3 15) base3_15 &&
      basicTree 3 15 base3_15) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_15 : Prepared 3 15 := Or.inr ⟨base3_15,init3_15⟩

end Stage8Universal.D512
