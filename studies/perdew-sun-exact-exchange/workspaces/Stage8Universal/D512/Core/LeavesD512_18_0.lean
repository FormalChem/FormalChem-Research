import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base18_0 : Nat := baseWord 18 0
theorem init18_0 : initialOK (boxAt 18 0) (cachedGrid 18 0) base18_0 = true ∧
    basicTree 18 0 base18_0 = true := by
  have h : (initialOK (boxAt 18 0) (cachedGrid 18 0) base18_0 &&
      basicTree 18 0 base18_0) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_0 : Prepared 18 0 := Or.inr ⟨base18_0,init18_0⟩
def base18_1 : Nat := baseWord 18 1
theorem init18_1 : initialOK (boxAt 18 1) (cachedGrid 18 1) base18_1 = true ∧
    basicTree 18 1 base18_1 = true := by
  have h : (initialOK (boxAt 18 1) (cachedGrid 18 1) base18_1 &&
      basicTree 18 1 base18_1) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_1 : Prepared 18 1 := Or.inr ⟨base18_1,init18_1⟩
def base18_2 : Nat := baseWord 18 2
theorem init18_2 : initialOK (boxAt 18 2) (cachedGrid 18 2) base18_2 = true ∧
    basicTree 18 2 base18_2 = true := by
  have h : (initialOK (boxAt 18 2) (cachedGrid 18 2) base18_2 &&
      basicTree 18 2 base18_2) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_2 : Prepared 18 2 := Or.inr ⟨base18_2,init18_2⟩
def base18_3 : Nat := baseWord 18 3
theorem init18_3 : initialOK (boxAt 18 3) (cachedGrid 18 3) base18_3 = true ∧
    basicTree 18 3 base18_3 = true := by
  have h : (initialOK (boxAt 18 3) (cachedGrid 18 3) base18_3 &&
      basicTree 18 3 base18_3) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_3 : Prepared 18 3 := Or.inr ⟨base18_3,init18_3⟩
def base18_4 : Nat := baseWord 18 4
theorem init18_4 : initialOK (boxAt 18 4) (cachedGrid 18 4) base18_4 = true ∧
    basicTree 18 4 base18_4 = true := by
  have h : (initialOK (boxAt 18 4) (cachedGrid 18 4) base18_4 &&
      basicTree 18 4 base18_4) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_4 : Prepared 18 4 := Or.inr ⟨base18_4,init18_4⟩
def base18_5 : Nat := baseWord 18 5
theorem init18_5 : initialOK (boxAt 18 5) (cachedGrid 18 5) base18_5 = true ∧
    basicTree 18 5 base18_5 = true := by
  have h : (initialOK (boxAt 18 5) (cachedGrid 18 5) base18_5 &&
      basicTree 18 5 base18_5) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_5 : Prepared 18 5 := Or.inr ⟨base18_5,init18_5⟩
def base18_6 : Nat := baseWord 18 6
theorem init18_6 : initialOK (boxAt 18 6) (cachedGrid 18 6) base18_6 = true ∧
    basicTree 18 6 base18_6 = true := by
  have h : (initialOK (boxAt 18 6) (cachedGrid 18 6) base18_6 &&
      basicTree 18 6 base18_6) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_6 : Prepared 18 6 := Or.inr ⟨base18_6,init18_6⟩
def base18_7 : Nat := baseWord 18 7
theorem init18_7 : initialOK (boxAt 18 7) (cachedGrid 18 7) base18_7 = true ∧
    basicTree 18 7 base18_7 = true := by
  have h : (initialOK (boxAt 18 7) (cachedGrid 18 7) base18_7 &&
      basicTree 18 7 base18_7) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_7 : Prepared 18 7 := Or.inr ⟨base18_7,init18_7⟩
def base18_8 : Nat := baseWord 18 8
theorem init18_8 : initialOK (boxAt 18 8) (cachedGrid 18 8) base18_8 = true ∧
    basicTree 18 8 base18_8 = true := by
  have h : (initialOK (boxAt 18 8) (cachedGrid 18 8) base18_8 &&
      basicTree 18 8 base18_8) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_8 : Prepared 18 8 := Or.inr ⟨base18_8,init18_8⟩
def base18_9 : Nat := baseWord 18 9
theorem init18_9 : initialOK (boxAt 18 9) (cachedGrid 18 9) base18_9 = true ∧
    basicTree 18 9 base18_9 = true := by
  have h : (initialOK (boxAt 18 9) (cachedGrid 18 9) base18_9 &&
      basicTree 18 9 base18_9) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_9 : Prepared 18 9 := Or.inr ⟨base18_9,init18_9⟩
def base18_10 : Nat := baseWord 18 10
theorem init18_10 : initialOK (boxAt 18 10) (cachedGrid 18 10) base18_10 = true ∧
    basicTree 18 10 base18_10 = true := by
  have h : (initialOK (boxAt 18 10) (cachedGrid 18 10) base18_10 &&
      basicTree 18 10 base18_10) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_10 : Prepared 18 10 := Or.inr ⟨base18_10,init18_10⟩
def base18_11 : Nat := baseWord 18 11
theorem init18_11 : initialOK (boxAt 18 11) (cachedGrid 18 11) base18_11 = true ∧
    basicTree 18 11 base18_11 = true := by
  have h : (initialOK (boxAt 18 11) (cachedGrid 18 11) base18_11 &&
      basicTree 18 11 base18_11) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_11 : Prepared 18 11 := Or.inr ⟨base18_11,init18_11⟩
def base18_12 : Nat := baseWord 18 12
theorem init18_12 : initialOK (boxAt 18 12) (cachedGrid 18 12) base18_12 = true ∧
    basicTree 18 12 base18_12 = true := by
  have h : (initialOK (boxAt 18 12) (cachedGrid 18 12) base18_12 &&
      basicTree 18 12 base18_12) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_12 : Prepared 18 12 := Or.inr ⟨base18_12,init18_12⟩
def base18_13 : Nat := baseWord 18 13
theorem init18_13 : initialOK (boxAt 18 13) (cachedGrid 18 13) base18_13 = true ∧
    basicTree 18 13 base18_13 = true := by
  have h : (initialOK (boxAt 18 13) (cachedGrid 18 13) base18_13 &&
      basicTree 18 13 base18_13) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_13 : Prepared 18 13 := Or.inr ⟨base18_13,init18_13⟩
def base18_14 : Nat := baseWord 18 14
theorem init18_14 : initialOK (boxAt 18 14) (cachedGrid 18 14) base18_14 = true ∧
    basicTree 18 14 base18_14 = true := by
  have h : (initialOK (boxAt 18 14) (cachedGrid 18 14) base18_14 &&
      basicTree 18 14 base18_14) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_14 : Prepared 18 14 := Or.inr ⟨base18_14,init18_14⟩
def base18_15 : Nat := baseWord 18 15
theorem init18_15 : initialOK (boxAt 18 15) (cachedGrid 18 15) base18_15 = true ∧
    basicTree 18 15 base18_15 = true := by
  have h : (initialOK (boxAt 18 15) (cachedGrid 18 15) base18_15 &&
      basicTree 18 15 base18_15) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_15 : Prepared 18 15 := Or.inr ⟨base18_15,init18_15⟩

end Stage8Universal.D512
