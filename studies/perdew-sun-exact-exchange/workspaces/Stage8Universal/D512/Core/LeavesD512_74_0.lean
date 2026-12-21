import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base74_0 : Nat := baseWord 74 0
theorem init74_0 : initialOK (boxAt 74 0) (cachedGrid 74 0) base74_0 = true ∧
    basicTree 74 0 base74_0 = true := by
  have h : (initialOK (boxAt 74 0) (cachedGrid 74 0) base74_0 &&
      basicTree 74 0 base74_0) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_0 : Prepared 74 0 := Or.inr ⟨base74_0,init74_0⟩
def base74_1 : Nat := baseWord 74 1
theorem init74_1 : initialOK (boxAt 74 1) (cachedGrid 74 1) base74_1 = true ∧
    basicTree 74 1 base74_1 = true := by
  have h : (initialOK (boxAt 74 1) (cachedGrid 74 1) base74_1 &&
      basicTree 74 1 base74_1) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_1 : Prepared 74 1 := Or.inr ⟨base74_1,init74_1⟩
def base74_2 : Nat := baseWord 74 2
theorem init74_2 : initialOK (boxAt 74 2) (cachedGrid 74 2) base74_2 = true ∧
    basicTree 74 2 base74_2 = true := by
  have h : (initialOK (boxAt 74 2) (cachedGrid 74 2) base74_2 &&
      basicTree 74 2 base74_2) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_2 : Prepared 74 2 := Or.inr ⟨base74_2,init74_2⟩
def base74_3 : Nat := baseWord 74 3
theorem init74_3 : initialOK (boxAt 74 3) (cachedGrid 74 3) base74_3 = true ∧
    basicTree 74 3 base74_3 = true := by
  have h : (initialOK (boxAt 74 3) (cachedGrid 74 3) base74_3 &&
      basicTree 74 3 base74_3) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_3 : Prepared 74 3 := Or.inr ⟨base74_3,init74_3⟩
def base74_4 : Nat := baseWord 74 4
theorem init74_4 : initialOK (boxAt 74 4) (cachedGrid 74 4) base74_4 = true ∧
    basicTree 74 4 base74_4 = true := by
  have h : (initialOK (boxAt 74 4) (cachedGrid 74 4) base74_4 &&
      basicTree 74 4 base74_4) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_4 : Prepared 74 4 := Or.inr ⟨base74_4,init74_4⟩
def base74_5 : Nat := baseWord 74 5
theorem init74_5 : initialOK (boxAt 74 5) (cachedGrid 74 5) base74_5 = true ∧
    basicTree 74 5 base74_5 = true := by
  have h : (initialOK (boxAt 74 5) (cachedGrid 74 5) base74_5 &&
      basicTree 74 5 base74_5) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_5 : Prepared 74 5 := Or.inr ⟨base74_5,init74_5⟩
def base74_6 : Nat := baseWord 74 6
theorem init74_6 : initialOK (boxAt 74 6) (cachedGrid 74 6) base74_6 = true ∧
    basicTree 74 6 base74_6 = true := by
  have h : (initialOK (boxAt 74 6) (cachedGrid 74 6) base74_6 &&
      basicTree 74 6 base74_6) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_6 : Prepared 74 6 := Or.inr ⟨base74_6,init74_6⟩
def base74_7 : Nat := baseWord 74 7
theorem init74_7 : initialOK (boxAt 74 7) (cachedGrid 74 7) base74_7 = true ∧
    basicTree 74 7 base74_7 = true := by
  have h : (initialOK (boxAt 74 7) (cachedGrid 74 7) base74_7 &&
      basicTree 74 7 base74_7) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_7 : Prepared 74 7 := Or.inr ⟨base74_7,init74_7⟩
def base74_8 : Nat := baseWord 74 8
theorem init74_8 : initialOK (boxAt 74 8) (cachedGrid 74 8) base74_8 = true ∧
    basicTree 74 8 base74_8 = true := by
  have h : (initialOK (boxAt 74 8) (cachedGrid 74 8) base74_8 &&
      basicTree 74 8 base74_8) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_8 : Prepared 74 8 := Or.inr ⟨base74_8,init74_8⟩
def base74_9 : Nat := baseWord 74 9
theorem init74_9 : initialOK (boxAt 74 9) (cachedGrid 74 9) base74_9 = true ∧
    basicTree 74 9 base74_9 = true := by
  have h : (initialOK (boxAt 74 9) (cachedGrid 74 9) base74_9 &&
      basicTree 74 9 base74_9) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_9 : Prepared 74 9 := Or.inr ⟨base74_9,init74_9⟩
def base74_10 : Nat := baseWord 74 10
theorem init74_10 : initialOK (boxAt 74 10) (cachedGrid 74 10) base74_10 = true ∧
    basicTree 74 10 base74_10 = true := by
  have h : (initialOK (boxAt 74 10) (cachedGrid 74 10) base74_10 &&
      basicTree 74 10 base74_10) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_10 : Prepared 74 10 := Or.inr ⟨base74_10,init74_10⟩
def base74_11 : Nat := baseWord 74 11
theorem init74_11 : initialOK (boxAt 74 11) (cachedGrid 74 11) base74_11 = true ∧
    basicTree 74 11 base74_11 = true := by
  have h : (initialOK (boxAt 74 11) (cachedGrid 74 11) base74_11 &&
      basicTree 74 11 base74_11) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_11 : Prepared 74 11 := Or.inr ⟨base74_11,init74_11⟩
def base74_12 : Nat := baseWord 74 12
theorem init74_12 : initialOK (boxAt 74 12) (cachedGrid 74 12) base74_12 = true ∧
    basicTree 74 12 base74_12 = true := by
  have h : (initialOK (boxAt 74 12) (cachedGrid 74 12) base74_12 &&
      basicTree 74 12 base74_12) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_12 : Prepared 74 12 := Or.inr ⟨base74_12,init74_12⟩
def base74_13 : Nat := baseWord 74 13
theorem init74_13 : initialOK (boxAt 74 13) (cachedGrid 74 13) base74_13 = true ∧
    basicTree 74 13 base74_13 = true := by
  have h : (initialOK (boxAt 74 13) (cachedGrid 74 13) base74_13 &&
      basicTree 74 13 base74_13) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_13 : Prepared 74 13 := Or.inr ⟨base74_13,init74_13⟩
def base74_14 : Nat := baseWord 74 14
theorem init74_14 : initialOK (boxAt 74 14) (cachedGrid 74 14) base74_14 = true ∧
    basicTree 74 14 base74_14 = true := by
  have h : (initialOK (boxAt 74 14) (cachedGrid 74 14) base74_14 &&
      basicTree 74 14 base74_14) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_14 : Prepared 74 14 := Or.inr ⟨base74_14,init74_14⟩
def base74_15 : Nat := baseWord 74 15
theorem init74_15 : initialOK (boxAt 74 15) (cachedGrid 74 15) base74_15 = true ∧
    basicTree 74 15 base74_15 = true := by
  have h : (initialOK (boxAt 74 15) (cachedGrid 74 15) base74_15 &&
      basicTree 74 15 base74_15) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_15 : Prepared 74 15 := Or.inr ⟨base74_15,init74_15⟩

end Stage8Universal.D512
