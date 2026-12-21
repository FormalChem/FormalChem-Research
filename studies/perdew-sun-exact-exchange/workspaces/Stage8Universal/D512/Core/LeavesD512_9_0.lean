import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_0 : Nat := baseWord 9 0
theorem init9_0 : initialOK (boxAt 9 0) (cachedGrid 9 0) base9_0 = true ∧
    basicTree 9 0 base9_0 = true := by
  have h : (initialOK (boxAt 9 0) (cachedGrid 9 0) base9_0 &&
      basicTree 9 0 base9_0) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_0 : Prepared 9 0 := Or.inr ⟨base9_0,init9_0⟩
def base9_1 : Nat := baseWord 9 1
theorem init9_1 : initialOK (boxAt 9 1) (cachedGrid 9 1) base9_1 = true ∧
    basicTree 9 1 base9_1 = true := by
  have h : (initialOK (boxAt 9 1) (cachedGrid 9 1) base9_1 &&
      basicTree 9 1 base9_1) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_1 : Prepared 9 1 := Or.inr ⟨base9_1,init9_1⟩
def base9_2 : Nat := baseWord 9 2
theorem init9_2 : initialOK (boxAt 9 2) (cachedGrid 9 2) base9_2 = true ∧
    basicTree 9 2 base9_2 = true := by
  have h : (initialOK (boxAt 9 2) (cachedGrid 9 2) base9_2 &&
      basicTree 9 2 base9_2) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_2 : Prepared 9 2 := Or.inr ⟨base9_2,init9_2⟩
def base9_3 : Nat := baseWord 9 3
theorem init9_3 : initialOK (boxAt 9 3) (cachedGrid 9 3) base9_3 = true ∧
    basicTree 9 3 base9_3 = true := by
  have h : (initialOK (boxAt 9 3) (cachedGrid 9 3) base9_3 &&
      basicTree 9 3 base9_3) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_3 : Prepared 9 3 := Or.inr ⟨base9_3,init9_3⟩
def base9_4 : Nat := baseWord 9 4
theorem init9_4 : initialOK (boxAt 9 4) (cachedGrid 9 4) base9_4 = true ∧
    basicTree 9 4 base9_4 = true := by
  have h : (initialOK (boxAt 9 4) (cachedGrid 9 4) base9_4 &&
      basicTree 9 4 base9_4) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_4 : Prepared 9 4 := Or.inr ⟨base9_4,init9_4⟩
def base9_5 : Nat := baseWord 9 5
theorem init9_5 : initialOK (boxAt 9 5) (cachedGrid 9 5) base9_5 = true ∧
    basicTree 9 5 base9_5 = true := by
  have h : (initialOK (boxAt 9 5) (cachedGrid 9 5) base9_5 &&
      basicTree 9 5 base9_5) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_5 : Prepared 9 5 := Or.inr ⟨base9_5,init9_5⟩
def base9_6 : Nat := baseWord 9 6
theorem init9_6 : initialOK (boxAt 9 6) (cachedGrid 9 6) base9_6 = true ∧
    basicTree 9 6 base9_6 = true := by
  have h : (initialOK (boxAt 9 6) (cachedGrid 9 6) base9_6 &&
      basicTree 9 6 base9_6) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_6 : Prepared 9 6 := Or.inr ⟨base9_6,init9_6⟩
def base9_7 : Nat := baseWord 9 7
theorem init9_7 : initialOK (boxAt 9 7) (cachedGrid 9 7) base9_7 = true ∧
    basicTree 9 7 base9_7 = true := by
  have h : (initialOK (boxAt 9 7) (cachedGrid 9 7) base9_7 &&
      basicTree 9 7 base9_7) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_7 : Prepared 9 7 := Or.inr ⟨base9_7,init9_7⟩
def base9_8 : Nat := baseWord 9 8
theorem init9_8 : initialOK (boxAt 9 8) (cachedGrid 9 8) base9_8 = true ∧
    basicTree 9 8 base9_8 = true := by
  have h : (initialOK (boxAt 9 8) (cachedGrid 9 8) base9_8 &&
      basicTree 9 8 base9_8) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_8 : Prepared 9 8 := Or.inr ⟨base9_8,init9_8⟩
def base9_9 : Nat := baseWord 9 9
theorem init9_9 : initialOK (boxAt 9 9) (cachedGrid 9 9) base9_9 = true ∧
    basicTree 9 9 base9_9 = true := by
  have h : (initialOK (boxAt 9 9) (cachedGrid 9 9) base9_9 &&
      basicTree 9 9 base9_9) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_9 : Prepared 9 9 := Or.inr ⟨base9_9,init9_9⟩
def base9_10 : Nat := baseWord 9 10
theorem init9_10 : initialOK (boxAt 9 10) (cachedGrid 9 10) base9_10 = true ∧
    basicTree 9 10 base9_10 = true := by
  have h : (initialOK (boxAt 9 10) (cachedGrid 9 10) base9_10 &&
      basicTree 9 10 base9_10) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_10 : Prepared 9 10 := Or.inr ⟨base9_10,init9_10⟩
def base9_11 : Nat := baseWord 9 11
theorem init9_11 : initialOK (boxAt 9 11) (cachedGrid 9 11) base9_11 = true ∧
    basicTree 9 11 base9_11 = true := by
  have h : (initialOK (boxAt 9 11) (cachedGrid 9 11) base9_11 &&
      basicTree 9 11 base9_11) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_11 : Prepared 9 11 := Or.inr ⟨base9_11,init9_11⟩
def base9_12 : Nat := baseWord 9 12
theorem init9_12 : initialOK (boxAt 9 12) (cachedGrid 9 12) base9_12 = true ∧
    basicTree 9 12 base9_12 = true := by
  have h : (initialOK (boxAt 9 12) (cachedGrid 9 12) base9_12 &&
      basicTree 9 12 base9_12) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_12 : Prepared 9 12 := Or.inr ⟨base9_12,init9_12⟩
def base9_13 : Nat := baseWord 9 13
theorem init9_13 : initialOK (boxAt 9 13) (cachedGrid 9 13) base9_13 = true ∧
    basicTree 9 13 base9_13 = true := by
  have h : (initialOK (boxAt 9 13) (cachedGrid 9 13) base9_13 &&
      basicTree 9 13 base9_13) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_13 : Prepared 9 13 := Or.inr ⟨base9_13,init9_13⟩
def base9_14 : Nat := baseWord 9 14
theorem init9_14 : initialOK (boxAt 9 14) (cachedGrid 9 14) base9_14 = true ∧
    basicTree 9 14 base9_14 = true := by
  have h : (initialOK (boxAt 9 14) (cachedGrid 9 14) base9_14 &&
      basicTree 9 14 base9_14) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_14 : Prepared 9 14 := Or.inr ⟨base9_14,init9_14⟩
def base9_15 : Nat := baseWord 9 15
theorem init9_15 : initialOK (boxAt 9 15) (cachedGrid 9 15) base9_15 = true ∧
    basicTree 9 15 base9_15 = true := by
  have h : (initialOK (boxAt 9 15) (cachedGrid 9 15) base9_15 &&
      basicTree 9 15 base9_15) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_15 : Prepared 9 15 := Or.inr ⟨base9_15,init9_15⟩

end Stage8Universal.D512
