import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base35_0 : Nat := baseWord 35 0
theorem init35_0 : initialOK (boxAt 35 0) (cachedGrid 35 0) base35_0 = true ∧
    basicTree 35 0 base35_0 = true := by
  have h : (initialOK (boxAt 35 0) (cachedGrid 35 0) base35_0 &&
      basicTree 35 0 base35_0) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_0 : Prepared 35 0 := Or.inr ⟨base35_0,init35_0⟩
def base35_1 : Nat := baseWord 35 1
theorem init35_1 : initialOK (boxAt 35 1) (cachedGrid 35 1) base35_1 = true ∧
    basicTree 35 1 base35_1 = true := by
  have h : (initialOK (boxAt 35 1) (cachedGrid 35 1) base35_1 &&
      basicTree 35 1 base35_1) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_1 : Prepared 35 1 := Or.inr ⟨base35_1,init35_1⟩
def base35_2 : Nat := baseWord 35 2
theorem init35_2 : initialOK (boxAt 35 2) (cachedGrid 35 2) base35_2 = true ∧
    basicTree 35 2 base35_2 = true := by
  have h : (initialOK (boxAt 35 2) (cachedGrid 35 2) base35_2 &&
      basicTree 35 2 base35_2) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_2 : Prepared 35 2 := Or.inr ⟨base35_2,init35_2⟩
def base35_3 : Nat := baseWord 35 3
theorem init35_3 : initialOK (boxAt 35 3) (cachedGrid 35 3) base35_3 = true ∧
    basicTree 35 3 base35_3 = true := by
  have h : (initialOK (boxAt 35 3) (cachedGrid 35 3) base35_3 &&
      basicTree 35 3 base35_3) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_3 : Prepared 35 3 := Or.inr ⟨base35_3,init35_3⟩
def base35_4 : Nat := baseWord 35 4
theorem init35_4 : initialOK (boxAt 35 4) (cachedGrid 35 4) base35_4 = true ∧
    basicTree 35 4 base35_4 = true := by
  have h : (initialOK (boxAt 35 4) (cachedGrid 35 4) base35_4 &&
      basicTree 35 4 base35_4) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_4 : Prepared 35 4 := Or.inr ⟨base35_4,init35_4⟩
def base35_5 : Nat := baseWord 35 5
theorem init35_5 : initialOK (boxAt 35 5) (cachedGrid 35 5) base35_5 = true ∧
    basicTree 35 5 base35_5 = true := by
  have h : (initialOK (boxAt 35 5) (cachedGrid 35 5) base35_5 &&
      basicTree 35 5 base35_5) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_5 : Prepared 35 5 := Or.inr ⟨base35_5,init35_5⟩
def base35_6 : Nat := baseWord 35 6
theorem init35_6 : initialOK (boxAt 35 6) (cachedGrid 35 6) base35_6 = true ∧
    basicTree 35 6 base35_6 = true := by
  have h : (initialOK (boxAt 35 6) (cachedGrid 35 6) base35_6 &&
      basicTree 35 6 base35_6) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_6 : Prepared 35 6 := Or.inr ⟨base35_6,init35_6⟩
def base35_7 : Nat := baseWord 35 7
theorem init35_7 : initialOK (boxAt 35 7) (cachedGrid 35 7) base35_7 = true ∧
    basicTree 35 7 base35_7 = true := by
  have h : (initialOK (boxAt 35 7) (cachedGrid 35 7) base35_7 &&
      basicTree 35 7 base35_7) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_7 : Prepared 35 7 := Or.inr ⟨base35_7,init35_7⟩
def base35_8 : Nat := baseWord 35 8
theorem init35_8 : initialOK (boxAt 35 8) (cachedGrid 35 8) base35_8 = true ∧
    basicTree 35 8 base35_8 = true := by
  have h : (initialOK (boxAt 35 8) (cachedGrid 35 8) base35_8 &&
      basicTree 35 8 base35_8) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_8 : Prepared 35 8 := Or.inr ⟨base35_8,init35_8⟩
def base35_9 : Nat := baseWord 35 9
theorem init35_9 : initialOK (boxAt 35 9) (cachedGrid 35 9) base35_9 = true ∧
    basicTree 35 9 base35_9 = true := by
  have h : (initialOK (boxAt 35 9) (cachedGrid 35 9) base35_9 &&
      basicTree 35 9 base35_9) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_9 : Prepared 35 9 := Or.inr ⟨base35_9,init35_9⟩
def base35_10 : Nat := baseWord 35 10
theorem init35_10 : initialOK (boxAt 35 10) (cachedGrid 35 10) base35_10 = true ∧
    basicTree 35 10 base35_10 = true := by
  have h : (initialOK (boxAt 35 10) (cachedGrid 35 10) base35_10 &&
      basicTree 35 10 base35_10) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_10 : Prepared 35 10 := Or.inr ⟨base35_10,init35_10⟩
def base35_11 : Nat := baseWord 35 11
theorem init35_11 : initialOK (boxAt 35 11) (cachedGrid 35 11) base35_11 = true ∧
    basicTree 35 11 base35_11 = true := by
  have h : (initialOK (boxAt 35 11) (cachedGrid 35 11) base35_11 &&
      basicTree 35 11 base35_11) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_11 : Prepared 35 11 := Or.inr ⟨base35_11,init35_11⟩
def base35_12 : Nat := baseWord 35 12
theorem init35_12 : initialOK (boxAt 35 12) (cachedGrid 35 12) base35_12 = true ∧
    basicTree 35 12 base35_12 = true := by
  have h : (initialOK (boxAt 35 12) (cachedGrid 35 12) base35_12 &&
      basicTree 35 12 base35_12) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_12 : Prepared 35 12 := Or.inr ⟨base35_12,init35_12⟩
def base35_13 : Nat := baseWord 35 13
theorem init35_13 : initialOK (boxAt 35 13) (cachedGrid 35 13) base35_13 = true ∧
    basicTree 35 13 base35_13 = true := by
  have h : (initialOK (boxAt 35 13) (cachedGrid 35 13) base35_13 &&
      basicTree 35 13 base35_13) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_13 : Prepared 35 13 := Or.inr ⟨base35_13,init35_13⟩
def base35_14 : Nat := baseWord 35 14
theorem init35_14 : initialOK (boxAt 35 14) (cachedGrid 35 14) base35_14 = true ∧
    basicTree 35 14 base35_14 = true := by
  have h : (initialOK (boxAt 35 14) (cachedGrid 35 14) base35_14 &&
      basicTree 35 14 base35_14) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_14 : Prepared 35 14 := Or.inr ⟨base35_14,init35_14⟩
def base35_15 : Nat := baseWord 35 15
theorem init35_15 : initialOK (boxAt 35 15) (cachedGrid 35 15) base35_15 = true ∧
    basicTree 35 15 base35_15 = true := by
  have h : (initialOK (boxAt 35 15) (cachedGrid 35 15) base35_15 &&
      basicTree 35 15 base35_15) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_15 : Prepared 35 15 := Or.inr ⟨base35_15,init35_15⟩

end Stage8Universal.D512
