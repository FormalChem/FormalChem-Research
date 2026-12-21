import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base75_0 : Nat := baseWord 75 0
theorem init75_0 : initialOK (boxAt 75 0) (cachedGrid 75 0) base75_0 = true ∧
    basicTree 75 0 base75_0 = true := by
  have h : (initialOK (boxAt 75 0) (cachedGrid 75 0) base75_0 &&
      basicTree 75 0 base75_0) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_0 : Prepared 75 0 := Or.inr ⟨base75_0,init75_0⟩
def base75_1 : Nat := baseWord 75 1
theorem init75_1 : initialOK (boxAt 75 1) (cachedGrid 75 1) base75_1 = true ∧
    basicTree 75 1 base75_1 = true := by
  have h : (initialOK (boxAt 75 1) (cachedGrid 75 1) base75_1 &&
      basicTree 75 1 base75_1) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_1 : Prepared 75 1 := Or.inr ⟨base75_1,init75_1⟩
def base75_2 : Nat := baseWord 75 2
theorem init75_2 : initialOK (boxAt 75 2) (cachedGrid 75 2) base75_2 = true ∧
    basicTree 75 2 base75_2 = true := by
  have h : (initialOK (boxAt 75 2) (cachedGrid 75 2) base75_2 &&
      basicTree 75 2 base75_2) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_2 : Prepared 75 2 := Or.inr ⟨base75_2,init75_2⟩
def base75_3 : Nat := baseWord 75 3
theorem init75_3 : initialOK (boxAt 75 3) (cachedGrid 75 3) base75_3 = true ∧
    basicTree 75 3 base75_3 = true := by
  have h : (initialOK (boxAt 75 3) (cachedGrid 75 3) base75_3 &&
      basicTree 75 3 base75_3) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_3 : Prepared 75 3 := Or.inr ⟨base75_3,init75_3⟩
def base75_4 : Nat := baseWord 75 4
theorem init75_4 : initialOK (boxAt 75 4) (cachedGrid 75 4) base75_4 = true ∧
    basicTree 75 4 base75_4 = true := by
  have h : (initialOK (boxAt 75 4) (cachedGrid 75 4) base75_4 &&
      basicTree 75 4 base75_4) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_4 : Prepared 75 4 := Or.inr ⟨base75_4,init75_4⟩
def base75_5 : Nat := baseWord 75 5
theorem init75_5 : initialOK (boxAt 75 5) (cachedGrid 75 5) base75_5 = true ∧
    basicTree 75 5 base75_5 = true := by
  have h : (initialOK (boxAt 75 5) (cachedGrid 75 5) base75_5 &&
      basicTree 75 5 base75_5) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_5 : Prepared 75 5 := Or.inr ⟨base75_5,init75_5⟩
def base75_6 : Nat := baseWord 75 6
theorem init75_6 : initialOK (boxAt 75 6) (cachedGrid 75 6) base75_6 = true ∧
    basicTree 75 6 base75_6 = true := by
  have h : (initialOK (boxAt 75 6) (cachedGrid 75 6) base75_6 &&
      basicTree 75 6 base75_6) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_6 : Prepared 75 6 := Or.inr ⟨base75_6,init75_6⟩
def base75_7 : Nat := baseWord 75 7
theorem init75_7 : initialOK (boxAt 75 7) (cachedGrid 75 7) base75_7 = true ∧
    basicTree 75 7 base75_7 = true := by
  have h : (initialOK (boxAt 75 7) (cachedGrid 75 7) base75_7 &&
      basicTree 75 7 base75_7) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_7 : Prepared 75 7 := Or.inr ⟨base75_7,init75_7⟩
def base75_8 : Nat := baseWord 75 8
theorem init75_8 : initialOK (boxAt 75 8) (cachedGrid 75 8) base75_8 = true ∧
    basicTree 75 8 base75_8 = true := by
  have h : (initialOK (boxAt 75 8) (cachedGrid 75 8) base75_8 &&
      basicTree 75 8 base75_8) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_8 : Prepared 75 8 := Or.inr ⟨base75_8,init75_8⟩
def base75_9 : Nat := baseWord 75 9
theorem init75_9 : initialOK (boxAt 75 9) (cachedGrid 75 9) base75_9 = true ∧
    basicTree 75 9 base75_9 = true := by
  have h : (initialOK (boxAt 75 9) (cachedGrid 75 9) base75_9 &&
      basicTree 75 9 base75_9) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_9 : Prepared 75 9 := Or.inr ⟨base75_9,init75_9⟩
def base75_10 : Nat := baseWord 75 10
theorem init75_10 : initialOK (boxAt 75 10) (cachedGrid 75 10) base75_10 = true ∧
    basicTree 75 10 base75_10 = true := by
  have h : (initialOK (boxAt 75 10) (cachedGrid 75 10) base75_10 &&
      basicTree 75 10 base75_10) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_10 : Prepared 75 10 := Or.inr ⟨base75_10,init75_10⟩
def base75_11 : Nat := baseWord 75 11
theorem init75_11 : initialOK (boxAt 75 11) (cachedGrid 75 11) base75_11 = true ∧
    basicTree 75 11 base75_11 = true := by
  have h : (initialOK (boxAt 75 11) (cachedGrid 75 11) base75_11 &&
      basicTree 75 11 base75_11) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_11 : Prepared 75 11 := Or.inr ⟨base75_11,init75_11⟩
def base75_12 : Nat := baseWord 75 12
theorem init75_12 : initialOK (boxAt 75 12) (cachedGrid 75 12) base75_12 = true ∧
    basicTree 75 12 base75_12 = true := by
  have h : (initialOK (boxAt 75 12) (cachedGrid 75 12) base75_12 &&
      basicTree 75 12 base75_12) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_12 : Prepared 75 12 := Or.inr ⟨base75_12,init75_12⟩
def base75_13 : Nat := baseWord 75 13
theorem init75_13 : initialOK (boxAt 75 13) (cachedGrid 75 13) base75_13 = true ∧
    basicTree 75 13 base75_13 = true := by
  have h : (initialOK (boxAt 75 13) (cachedGrid 75 13) base75_13 &&
      basicTree 75 13 base75_13) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_13 : Prepared 75 13 := Or.inr ⟨base75_13,init75_13⟩
def base75_14 : Nat := baseWord 75 14
theorem init75_14 : initialOK (boxAt 75 14) (cachedGrid 75 14) base75_14 = true ∧
    basicTree 75 14 base75_14 = true := by
  have h : (initialOK (boxAt 75 14) (cachedGrid 75 14) base75_14 &&
      basicTree 75 14 base75_14) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_14 : Prepared 75 14 := Or.inr ⟨base75_14,init75_14⟩
def base75_15 : Nat := baseWord 75 15
theorem init75_15 : initialOK (boxAt 75 15) (cachedGrid 75 15) base75_15 = true ∧
    basicTree 75 15 base75_15 = true := by
  have h : (initialOK (boxAt 75 15) (cachedGrid 75 15) base75_15 &&
      basicTree 75 15 base75_15) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_15 : Prepared 75 15 := Or.inr ⟨base75_15,init75_15⟩

end Stage8Universal.D512
