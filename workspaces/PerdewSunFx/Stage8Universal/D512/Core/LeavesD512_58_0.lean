import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base58_0 : Nat := baseWord 58 0
theorem init58_0 : initialOK (boxAt 58 0) (cachedGrid 58 0) base58_0 = true ∧
    basicTree 58 0 base58_0 = true := by
  have h : (initialOK (boxAt 58 0) (cachedGrid 58 0) base58_0 &&
      basicTree 58 0 base58_0) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_0 : Prepared 58 0 := Or.inr ⟨base58_0,init58_0⟩
def base58_1 : Nat := baseWord 58 1
theorem init58_1 : initialOK (boxAt 58 1) (cachedGrid 58 1) base58_1 = true ∧
    basicTree 58 1 base58_1 = true := by
  have h : (initialOK (boxAt 58 1) (cachedGrid 58 1) base58_1 &&
      basicTree 58 1 base58_1) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_1 : Prepared 58 1 := Or.inr ⟨base58_1,init58_1⟩
def base58_2 : Nat := baseWord 58 2
theorem init58_2 : initialOK (boxAt 58 2) (cachedGrid 58 2) base58_2 = true ∧
    basicTree 58 2 base58_2 = true := by
  have h : (initialOK (boxAt 58 2) (cachedGrid 58 2) base58_2 &&
      basicTree 58 2 base58_2) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_2 : Prepared 58 2 := Or.inr ⟨base58_2,init58_2⟩
def base58_3 : Nat := baseWord 58 3
theorem init58_3 : initialOK (boxAt 58 3) (cachedGrid 58 3) base58_3 = true ∧
    basicTree 58 3 base58_3 = true := by
  have h : (initialOK (boxAt 58 3) (cachedGrid 58 3) base58_3 &&
      basicTree 58 3 base58_3) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_3 : Prepared 58 3 := Or.inr ⟨base58_3,init58_3⟩
def base58_4 : Nat := baseWord 58 4
theorem init58_4 : initialOK (boxAt 58 4) (cachedGrid 58 4) base58_4 = true ∧
    basicTree 58 4 base58_4 = true := by
  have h : (initialOK (boxAt 58 4) (cachedGrid 58 4) base58_4 &&
      basicTree 58 4 base58_4) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_4 : Prepared 58 4 := Or.inr ⟨base58_4,init58_4⟩
def base58_5 : Nat := baseWord 58 5
theorem init58_5 : initialOK (boxAt 58 5) (cachedGrid 58 5) base58_5 = true ∧
    basicTree 58 5 base58_5 = true := by
  have h : (initialOK (boxAt 58 5) (cachedGrid 58 5) base58_5 &&
      basicTree 58 5 base58_5) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_5 : Prepared 58 5 := Or.inr ⟨base58_5,init58_5⟩
def base58_6 : Nat := baseWord 58 6
theorem init58_6 : initialOK (boxAt 58 6) (cachedGrid 58 6) base58_6 = true ∧
    basicTree 58 6 base58_6 = true := by
  have h : (initialOK (boxAt 58 6) (cachedGrid 58 6) base58_6 &&
      basicTree 58 6 base58_6) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_6 : Prepared 58 6 := Or.inr ⟨base58_6,init58_6⟩
def base58_7 : Nat := baseWord 58 7
theorem init58_7 : initialOK (boxAt 58 7) (cachedGrid 58 7) base58_7 = true ∧
    basicTree 58 7 base58_7 = true := by
  have h : (initialOK (boxAt 58 7) (cachedGrid 58 7) base58_7 &&
      basicTree 58 7 base58_7) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_7 : Prepared 58 7 := Or.inr ⟨base58_7,init58_7⟩
def base58_8 : Nat := baseWord 58 8
theorem init58_8 : initialOK (boxAt 58 8) (cachedGrid 58 8) base58_8 = true ∧
    basicTree 58 8 base58_8 = true := by
  have h : (initialOK (boxAt 58 8) (cachedGrid 58 8) base58_8 &&
      basicTree 58 8 base58_8) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_8 : Prepared 58 8 := Or.inr ⟨base58_8,init58_8⟩
def base58_9 : Nat := baseWord 58 9
theorem init58_9 : initialOK (boxAt 58 9) (cachedGrid 58 9) base58_9 = true ∧
    basicTree 58 9 base58_9 = true := by
  have h : (initialOK (boxAt 58 9) (cachedGrid 58 9) base58_9 &&
      basicTree 58 9 base58_9) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_9 : Prepared 58 9 := Or.inr ⟨base58_9,init58_9⟩
def base58_10 : Nat := baseWord 58 10
theorem init58_10 : initialOK (boxAt 58 10) (cachedGrid 58 10) base58_10 = true ∧
    basicTree 58 10 base58_10 = true := by
  have h : (initialOK (boxAt 58 10) (cachedGrid 58 10) base58_10 &&
      basicTree 58 10 base58_10) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_10 : Prepared 58 10 := Or.inr ⟨base58_10,init58_10⟩
def base58_11 : Nat := baseWord 58 11
theorem init58_11 : initialOK (boxAt 58 11) (cachedGrid 58 11) base58_11 = true ∧
    basicTree 58 11 base58_11 = true := by
  have h : (initialOK (boxAt 58 11) (cachedGrid 58 11) base58_11 &&
      basicTree 58 11 base58_11) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_11 : Prepared 58 11 := Or.inr ⟨base58_11,init58_11⟩
def base58_12 : Nat := baseWord 58 12
theorem init58_12 : initialOK (boxAt 58 12) (cachedGrid 58 12) base58_12 = true ∧
    basicTree 58 12 base58_12 = true := by
  have h : (initialOK (boxAt 58 12) (cachedGrid 58 12) base58_12 &&
      basicTree 58 12 base58_12) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_12 : Prepared 58 12 := Or.inr ⟨base58_12,init58_12⟩
def base58_13 : Nat := baseWord 58 13
theorem init58_13 : initialOK (boxAt 58 13) (cachedGrid 58 13) base58_13 = true ∧
    basicTree 58 13 base58_13 = true := by
  have h : (initialOK (boxAt 58 13) (cachedGrid 58 13) base58_13 &&
      basicTree 58 13 base58_13) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_13 : Prepared 58 13 := Or.inr ⟨base58_13,init58_13⟩
def base58_14 : Nat := baseWord 58 14
theorem init58_14 : initialOK (boxAt 58 14) (cachedGrid 58 14) base58_14 = true ∧
    basicTree 58 14 base58_14 = true := by
  have h : (initialOK (boxAt 58 14) (cachedGrid 58 14) base58_14 &&
      basicTree 58 14 base58_14) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_14 : Prepared 58 14 := Or.inr ⟨base58_14,init58_14⟩
def base58_15 : Nat := baseWord 58 15
theorem init58_15 : initialOK (boxAt 58 15) (cachedGrid 58 15) base58_15 = true ∧
    basicTree 58 15 base58_15 = true := by
  have h : (initialOK (boxAt 58 15) (cachedGrid 58 15) base58_15 &&
      basicTree 58 15 base58_15) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_15 : Prepared 58 15 := Or.inr ⟨base58_15,init58_15⟩

end Stage8Universal.D512
