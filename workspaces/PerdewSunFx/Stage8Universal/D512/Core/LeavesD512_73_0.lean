import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base73_0 : Nat := baseWord 73 0
theorem init73_0 : initialOK (boxAt 73 0) (cachedGrid 73 0) base73_0 = true ∧
    basicTree 73 0 base73_0 = true := by
  have h : (initialOK (boxAt 73 0) (cachedGrid 73 0) base73_0 &&
      basicTree 73 0 base73_0) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_0 : Prepared 73 0 := Or.inr ⟨base73_0,init73_0⟩
def base73_1 : Nat := baseWord 73 1
theorem init73_1 : initialOK (boxAt 73 1) (cachedGrid 73 1) base73_1 = true ∧
    basicTree 73 1 base73_1 = true := by
  have h : (initialOK (boxAt 73 1) (cachedGrid 73 1) base73_1 &&
      basicTree 73 1 base73_1) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_1 : Prepared 73 1 := Or.inr ⟨base73_1,init73_1⟩
def base73_2 : Nat := baseWord 73 2
theorem init73_2 : initialOK (boxAt 73 2) (cachedGrid 73 2) base73_2 = true ∧
    basicTree 73 2 base73_2 = true := by
  have h : (initialOK (boxAt 73 2) (cachedGrid 73 2) base73_2 &&
      basicTree 73 2 base73_2) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_2 : Prepared 73 2 := Or.inr ⟨base73_2,init73_2⟩
def base73_3 : Nat := baseWord 73 3
theorem init73_3 : initialOK (boxAt 73 3) (cachedGrid 73 3) base73_3 = true ∧
    basicTree 73 3 base73_3 = true := by
  have h : (initialOK (boxAt 73 3) (cachedGrid 73 3) base73_3 &&
      basicTree 73 3 base73_3) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_3 : Prepared 73 3 := Or.inr ⟨base73_3,init73_3⟩
def base73_4 : Nat := baseWord 73 4
theorem init73_4 : initialOK (boxAt 73 4) (cachedGrid 73 4) base73_4 = true ∧
    basicTree 73 4 base73_4 = true := by
  have h : (initialOK (boxAt 73 4) (cachedGrid 73 4) base73_4 &&
      basicTree 73 4 base73_4) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_4 : Prepared 73 4 := Or.inr ⟨base73_4,init73_4⟩
def base73_5 : Nat := baseWord 73 5
theorem init73_5 : initialOK (boxAt 73 5) (cachedGrid 73 5) base73_5 = true ∧
    basicTree 73 5 base73_5 = true := by
  have h : (initialOK (boxAt 73 5) (cachedGrid 73 5) base73_5 &&
      basicTree 73 5 base73_5) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_5 : Prepared 73 5 := Or.inr ⟨base73_5,init73_5⟩
def base73_6 : Nat := baseWord 73 6
theorem init73_6 : initialOK (boxAt 73 6) (cachedGrid 73 6) base73_6 = true ∧
    basicTree 73 6 base73_6 = true := by
  have h : (initialOK (boxAt 73 6) (cachedGrid 73 6) base73_6 &&
      basicTree 73 6 base73_6) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_6 : Prepared 73 6 := Or.inr ⟨base73_6,init73_6⟩
def base73_7 : Nat := baseWord 73 7
theorem init73_7 : initialOK (boxAt 73 7) (cachedGrid 73 7) base73_7 = true ∧
    basicTree 73 7 base73_7 = true := by
  have h : (initialOK (boxAt 73 7) (cachedGrid 73 7) base73_7 &&
      basicTree 73 7 base73_7) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_7 : Prepared 73 7 := Or.inr ⟨base73_7,init73_7⟩
def base73_8 : Nat := baseWord 73 8
theorem init73_8 : initialOK (boxAt 73 8) (cachedGrid 73 8) base73_8 = true ∧
    basicTree 73 8 base73_8 = true := by
  have h : (initialOK (boxAt 73 8) (cachedGrid 73 8) base73_8 &&
      basicTree 73 8 base73_8) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_8 : Prepared 73 8 := Or.inr ⟨base73_8,init73_8⟩
def base73_9 : Nat := baseWord 73 9
theorem init73_9 : initialOK (boxAt 73 9) (cachedGrid 73 9) base73_9 = true ∧
    basicTree 73 9 base73_9 = true := by
  have h : (initialOK (boxAt 73 9) (cachedGrid 73 9) base73_9 &&
      basicTree 73 9 base73_9) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_9 : Prepared 73 9 := Or.inr ⟨base73_9,init73_9⟩
def base73_10 : Nat := baseWord 73 10
theorem init73_10 : initialOK (boxAt 73 10) (cachedGrid 73 10) base73_10 = true ∧
    basicTree 73 10 base73_10 = true := by
  have h : (initialOK (boxAt 73 10) (cachedGrid 73 10) base73_10 &&
      basicTree 73 10 base73_10) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_10 : Prepared 73 10 := Or.inr ⟨base73_10,init73_10⟩
def base73_11 : Nat := baseWord 73 11
theorem init73_11 : initialOK (boxAt 73 11) (cachedGrid 73 11) base73_11 = true ∧
    basicTree 73 11 base73_11 = true := by
  have h : (initialOK (boxAt 73 11) (cachedGrid 73 11) base73_11 &&
      basicTree 73 11 base73_11) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_11 : Prepared 73 11 := Or.inr ⟨base73_11,init73_11⟩
def base73_12 : Nat := baseWord 73 12
theorem init73_12 : initialOK (boxAt 73 12) (cachedGrid 73 12) base73_12 = true ∧
    basicTree 73 12 base73_12 = true := by
  have h : (initialOK (boxAt 73 12) (cachedGrid 73 12) base73_12 &&
      basicTree 73 12 base73_12) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_12 : Prepared 73 12 := Or.inr ⟨base73_12,init73_12⟩
def base73_13 : Nat := baseWord 73 13
theorem init73_13 : initialOK (boxAt 73 13) (cachedGrid 73 13) base73_13 = true ∧
    basicTree 73 13 base73_13 = true := by
  have h : (initialOK (boxAt 73 13) (cachedGrid 73 13) base73_13 &&
      basicTree 73 13 base73_13) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_13 : Prepared 73 13 := Or.inr ⟨base73_13,init73_13⟩
def base73_14 : Nat := baseWord 73 14
theorem init73_14 : initialOK (boxAt 73 14) (cachedGrid 73 14) base73_14 = true ∧
    basicTree 73 14 base73_14 = true := by
  have h : (initialOK (boxAt 73 14) (cachedGrid 73 14) base73_14 &&
      basicTree 73 14 base73_14) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_14 : Prepared 73 14 := Or.inr ⟨base73_14,init73_14⟩
def base73_15 : Nat := baseWord 73 15
theorem init73_15 : initialOK (boxAt 73 15) (cachedGrid 73 15) base73_15 = true ∧
    basicTree 73 15 base73_15 = true := by
  have h : (initialOK (boxAt 73 15) (cachedGrid 73 15) base73_15 &&
      basicTree 73 15 base73_15) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_15 : Prepared 73 15 := Or.inr ⟨base73_15,init73_15⟩

end Stage8Universal.D512
