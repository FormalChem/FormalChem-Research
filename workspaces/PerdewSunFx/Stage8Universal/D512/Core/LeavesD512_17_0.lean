import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_0 : Nat := baseWord 17 0
theorem init17_0 : initialOK (boxAt 17 0) (cachedGrid 17 0) base17_0 = true ∧
    basicTree 17 0 base17_0 = true := by
  have h : (initialOK (boxAt 17 0) (cachedGrid 17 0) base17_0 &&
      basicTree 17 0 base17_0) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_0 : Prepared 17 0 := Or.inr ⟨base17_0,init17_0⟩
def base17_1 : Nat := baseWord 17 1
theorem init17_1 : initialOK (boxAt 17 1) (cachedGrid 17 1) base17_1 = true ∧
    basicTree 17 1 base17_1 = true := by
  have h : (initialOK (boxAt 17 1) (cachedGrid 17 1) base17_1 &&
      basicTree 17 1 base17_1) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_1 : Prepared 17 1 := Or.inr ⟨base17_1,init17_1⟩
def base17_2 : Nat := baseWord 17 2
theorem init17_2 : initialOK (boxAt 17 2) (cachedGrid 17 2) base17_2 = true ∧
    basicTree 17 2 base17_2 = true := by
  have h : (initialOK (boxAt 17 2) (cachedGrid 17 2) base17_2 &&
      basicTree 17 2 base17_2) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_2 : Prepared 17 2 := Or.inr ⟨base17_2,init17_2⟩
def base17_3 : Nat := baseWord 17 3
theorem init17_3 : initialOK (boxAt 17 3) (cachedGrid 17 3) base17_3 = true ∧
    basicTree 17 3 base17_3 = true := by
  have h : (initialOK (boxAt 17 3) (cachedGrid 17 3) base17_3 &&
      basicTree 17 3 base17_3) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_3 : Prepared 17 3 := Or.inr ⟨base17_3,init17_3⟩
def base17_4 : Nat := baseWord 17 4
theorem init17_4 : initialOK (boxAt 17 4) (cachedGrid 17 4) base17_4 = true ∧
    basicTree 17 4 base17_4 = true := by
  have h : (initialOK (boxAt 17 4) (cachedGrid 17 4) base17_4 &&
      basicTree 17 4 base17_4) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_4 : Prepared 17 4 := Or.inr ⟨base17_4,init17_4⟩
def base17_5 : Nat := baseWord 17 5
theorem init17_5 : initialOK (boxAt 17 5) (cachedGrid 17 5) base17_5 = true ∧
    basicTree 17 5 base17_5 = true := by
  have h : (initialOK (boxAt 17 5) (cachedGrid 17 5) base17_5 &&
      basicTree 17 5 base17_5) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_5 : Prepared 17 5 := Or.inr ⟨base17_5,init17_5⟩
def base17_6 : Nat := baseWord 17 6
theorem init17_6 : initialOK (boxAt 17 6) (cachedGrid 17 6) base17_6 = true ∧
    basicTree 17 6 base17_6 = true := by
  have h : (initialOK (boxAt 17 6) (cachedGrid 17 6) base17_6 &&
      basicTree 17 6 base17_6) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_6 : Prepared 17 6 := Or.inr ⟨base17_6,init17_6⟩
def base17_7 : Nat := baseWord 17 7
theorem init17_7 : initialOK (boxAt 17 7) (cachedGrid 17 7) base17_7 = true ∧
    basicTree 17 7 base17_7 = true := by
  have h : (initialOK (boxAt 17 7) (cachedGrid 17 7) base17_7 &&
      basicTree 17 7 base17_7) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_7 : Prepared 17 7 := Or.inr ⟨base17_7,init17_7⟩
def base17_8 : Nat := baseWord 17 8
theorem init17_8 : initialOK (boxAt 17 8) (cachedGrid 17 8) base17_8 = true ∧
    basicTree 17 8 base17_8 = true := by
  have h : (initialOK (boxAt 17 8) (cachedGrid 17 8) base17_8 &&
      basicTree 17 8 base17_8) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_8 : Prepared 17 8 := Or.inr ⟨base17_8,init17_8⟩
def base17_9 : Nat := baseWord 17 9
theorem init17_9 : initialOK (boxAt 17 9) (cachedGrid 17 9) base17_9 = true ∧
    basicTree 17 9 base17_9 = true := by
  have h : (initialOK (boxAt 17 9) (cachedGrid 17 9) base17_9 &&
      basicTree 17 9 base17_9) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_9 : Prepared 17 9 := Or.inr ⟨base17_9,init17_9⟩
def base17_10 : Nat := baseWord 17 10
theorem init17_10 : initialOK (boxAt 17 10) (cachedGrid 17 10) base17_10 = true ∧
    basicTree 17 10 base17_10 = true := by
  have h : (initialOK (boxAt 17 10) (cachedGrid 17 10) base17_10 &&
      basicTree 17 10 base17_10) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_10 : Prepared 17 10 := Or.inr ⟨base17_10,init17_10⟩
def base17_11 : Nat := baseWord 17 11
theorem init17_11 : initialOK (boxAt 17 11) (cachedGrid 17 11) base17_11 = true ∧
    basicTree 17 11 base17_11 = true := by
  have h : (initialOK (boxAt 17 11) (cachedGrid 17 11) base17_11 &&
      basicTree 17 11 base17_11) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_11 : Prepared 17 11 := Or.inr ⟨base17_11,init17_11⟩
def base17_12 : Nat := baseWord 17 12
theorem init17_12 : initialOK (boxAt 17 12) (cachedGrid 17 12) base17_12 = true ∧
    basicTree 17 12 base17_12 = true := by
  have h : (initialOK (boxAt 17 12) (cachedGrid 17 12) base17_12 &&
      basicTree 17 12 base17_12) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_12 : Prepared 17 12 := Or.inr ⟨base17_12,init17_12⟩
def base17_13 : Nat := baseWord 17 13
theorem init17_13 : initialOK (boxAt 17 13) (cachedGrid 17 13) base17_13 = true ∧
    basicTree 17 13 base17_13 = true := by
  have h : (initialOK (boxAt 17 13) (cachedGrid 17 13) base17_13 &&
      basicTree 17 13 base17_13) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_13 : Prepared 17 13 := Or.inr ⟨base17_13,init17_13⟩
def base17_14 : Nat := baseWord 17 14
theorem init17_14 : initialOK (boxAt 17 14) (cachedGrid 17 14) base17_14 = true ∧
    basicTree 17 14 base17_14 = true := by
  have h : (initialOK (boxAt 17 14) (cachedGrid 17 14) base17_14 &&
      basicTree 17 14 base17_14) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_14 : Prepared 17 14 := Or.inr ⟨base17_14,init17_14⟩
def base17_15 : Nat := baseWord 17 15
theorem init17_15 : initialOK (boxAt 17 15) (cachedGrid 17 15) base17_15 = true ∧
    basicTree 17 15 base17_15 = true := by
  have h : (initialOK (boxAt 17 15) (cachedGrid 17 15) base17_15 &&
      basicTree 17 15 base17_15) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_15 : Prepared 17 15 := Or.inr ⟨base17_15,init17_15⟩

end Stage8Universal.D512
