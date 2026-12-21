import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base21_0 : Nat := baseWord 21 0
theorem init21_0 : initialOK (boxAt 21 0) (cachedGrid 21 0) base21_0 = true ∧
    basicTree 21 0 base21_0 = true := by
  have h : (initialOK (boxAt 21 0) (cachedGrid 21 0) base21_0 &&
      basicTree 21 0 base21_0) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_0 : Prepared 21 0 := Or.inr ⟨base21_0,init21_0⟩
def base21_1 : Nat := baseWord 21 1
theorem init21_1 : initialOK (boxAt 21 1) (cachedGrid 21 1) base21_1 = true ∧
    basicTree 21 1 base21_1 = true := by
  have h : (initialOK (boxAt 21 1) (cachedGrid 21 1) base21_1 &&
      basicTree 21 1 base21_1) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_1 : Prepared 21 1 := Or.inr ⟨base21_1,init21_1⟩
def base21_2 : Nat := baseWord 21 2
theorem init21_2 : initialOK (boxAt 21 2) (cachedGrid 21 2) base21_2 = true ∧
    basicTree 21 2 base21_2 = true := by
  have h : (initialOK (boxAt 21 2) (cachedGrid 21 2) base21_2 &&
      basicTree 21 2 base21_2) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_2 : Prepared 21 2 := Or.inr ⟨base21_2,init21_2⟩
def base21_3 : Nat := baseWord 21 3
theorem init21_3 : initialOK (boxAt 21 3) (cachedGrid 21 3) base21_3 = true ∧
    basicTree 21 3 base21_3 = true := by
  have h : (initialOK (boxAt 21 3) (cachedGrid 21 3) base21_3 &&
      basicTree 21 3 base21_3) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_3 : Prepared 21 3 := Or.inr ⟨base21_3,init21_3⟩
def base21_4 : Nat := baseWord 21 4
theorem init21_4 : initialOK (boxAt 21 4) (cachedGrid 21 4) base21_4 = true ∧
    basicTree 21 4 base21_4 = true := by
  have h : (initialOK (boxAt 21 4) (cachedGrid 21 4) base21_4 &&
      basicTree 21 4 base21_4) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_4 : Prepared 21 4 := Or.inr ⟨base21_4,init21_4⟩
def base21_5 : Nat := baseWord 21 5
theorem init21_5 : initialOK (boxAt 21 5) (cachedGrid 21 5) base21_5 = true ∧
    basicTree 21 5 base21_5 = true := by
  have h : (initialOK (boxAt 21 5) (cachedGrid 21 5) base21_5 &&
      basicTree 21 5 base21_5) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_5 : Prepared 21 5 := Or.inr ⟨base21_5,init21_5⟩
def base21_6 : Nat := baseWord 21 6
theorem init21_6 : initialOK (boxAt 21 6) (cachedGrid 21 6) base21_6 = true ∧
    basicTree 21 6 base21_6 = true := by
  have h : (initialOK (boxAt 21 6) (cachedGrid 21 6) base21_6 &&
      basicTree 21 6 base21_6) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_6 : Prepared 21 6 := Or.inr ⟨base21_6,init21_6⟩
def base21_7 : Nat := baseWord 21 7
theorem init21_7 : initialOK (boxAt 21 7) (cachedGrid 21 7) base21_7 = true ∧
    basicTree 21 7 base21_7 = true := by
  have h : (initialOK (boxAt 21 7) (cachedGrid 21 7) base21_7 &&
      basicTree 21 7 base21_7) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_7 : Prepared 21 7 := Or.inr ⟨base21_7,init21_7⟩
def base21_8 : Nat := baseWord 21 8
theorem init21_8 : initialOK (boxAt 21 8) (cachedGrid 21 8) base21_8 = true ∧
    basicTree 21 8 base21_8 = true := by
  have h : (initialOK (boxAt 21 8) (cachedGrid 21 8) base21_8 &&
      basicTree 21 8 base21_8) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_8 : Prepared 21 8 := Or.inr ⟨base21_8,init21_8⟩
def base21_9 : Nat := baseWord 21 9
theorem init21_9 : initialOK (boxAt 21 9) (cachedGrid 21 9) base21_9 = true ∧
    basicTree 21 9 base21_9 = true := by
  have h : (initialOK (boxAt 21 9) (cachedGrid 21 9) base21_9 &&
      basicTree 21 9 base21_9) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_9 : Prepared 21 9 := Or.inr ⟨base21_9,init21_9⟩
def base21_10 : Nat := baseWord 21 10
theorem init21_10 : initialOK (boxAt 21 10) (cachedGrid 21 10) base21_10 = true ∧
    basicTree 21 10 base21_10 = true := by
  have h : (initialOK (boxAt 21 10) (cachedGrid 21 10) base21_10 &&
      basicTree 21 10 base21_10) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_10 : Prepared 21 10 := Or.inr ⟨base21_10,init21_10⟩
def base21_11 : Nat := baseWord 21 11
theorem init21_11 : initialOK (boxAt 21 11) (cachedGrid 21 11) base21_11 = true ∧
    basicTree 21 11 base21_11 = true := by
  have h : (initialOK (boxAt 21 11) (cachedGrid 21 11) base21_11 &&
      basicTree 21 11 base21_11) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_11 : Prepared 21 11 := Or.inr ⟨base21_11,init21_11⟩
def base21_12 : Nat := baseWord 21 12
theorem init21_12 : initialOK (boxAt 21 12) (cachedGrid 21 12) base21_12 = true ∧
    basicTree 21 12 base21_12 = true := by
  have h : (initialOK (boxAt 21 12) (cachedGrid 21 12) base21_12 &&
      basicTree 21 12 base21_12) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_12 : Prepared 21 12 := Or.inr ⟨base21_12,init21_12⟩
def base21_13 : Nat := baseWord 21 13
theorem init21_13 : initialOK (boxAt 21 13) (cachedGrid 21 13) base21_13 = true ∧
    basicTree 21 13 base21_13 = true := by
  have h : (initialOK (boxAt 21 13) (cachedGrid 21 13) base21_13 &&
      basicTree 21 13 base21_13) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_13 : Prepared 21 13 := Or.inr ⟨base21_13,init21_13⟩
def base21_14 : Nat := baseWord 21 14
theorem init21_14 : initialOK (boxAt 21 14) (cachedGrid 21 14) base21_14 = true ∧
    basicTree 21 14 base21_14 = true := by
  have h : (initialOK (boxAt 21 14) (cachedGrid 21 14) base21_14 &&
      basicTree 21 14 base21_14) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_14 : Prepared 21 14 := Or.inr ⟨base21_14,init21_14⟩
def base21_15 : Nat := baseWord 21 15
theorem init21_15 : initialOK (boxAt 21 15) (cachedGrid 21 15) base21_15 = true ∧
    basicTree 21 15 base21_15 = true := by
  have h : (initialOK (boxAt 21 15) (cachedGrid 21 15) base21_15 &&
      basicTree 21 15 base21_15) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_15 : Prepared 21 15 := Or.inr ⟨base21_15,init21_15⟩

end Stage8Universal.D512
