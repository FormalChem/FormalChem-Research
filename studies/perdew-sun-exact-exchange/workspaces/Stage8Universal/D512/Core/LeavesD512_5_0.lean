import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_0 : Nat := baseWord 5 0
theorem init5_0 : initialOK (boxAt 5 0) (cachedGrid 5 0) base5_0 = true ∧
    basicTree 5 0 base5_0 = true := by
  have h : (initialOK (boxAt 5 0) (cachedGrid 5 0) base5_0 &&
      basicTree 5 0 base5_0) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_0 : Prepared 5 0 := Or.inr ⟨base5_0,init5_0⟩
def base5_1 : Nat := baseWord 5 1
theorem init5_1 : initialOK (boxAt 5 1) (cachedGrid 5 1) base5_1 = true ∧
    basicTree 5 1 base5_1 = true := by
  have h : (initialOK (boxAt 5 1) (cachedGrid 5 1) base5_1 &&
      basicTree 5 1 base5_1) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_1 : Prepared 5 1 := Or.inr ⟨base5_1,init5_1⟩
def base5_2 : Nat := baseWord 5 2
theorem init5_2 : initialOK (boxAt 5 2) (cachedGrid 5 2) base5_2 = true ∧
    basicTree 5 2 base5_2 = true := by
  have h : (initialOK (boxAt 5 2) (cachedGrid 5 2) base5_2 &&
      basicTree 5 2 base5_2) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_2 : Prepared 5 2 := Or.inr ⟨base5_2,init5_2⟩
def base5_3 : Nat := baseWord 5 3
theorem init5_3 : initialOK (boxAt 5 3) (cachedGrid 5 3) base5_3 = true ∧
    basicTree 5 3 base5_3 = true := by
  have h : (initialOK (boxAt 5 3) (cachedGrid 5 3) base5_3 &&
      basicTree 5 3 base5_3) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_3 : Prepared 5 3 := Or.inr ⟨base5_3,init5_3⟩
def base5_4 : Nat := baseWord 5 4
theorem init5_4 : initialOK (boxAt 5 4) (cachedGrid 5 4) base5_4 = true ∧
    basicTree 5 4 base5_4 = true := by
  have h : (initialOK (boxAt 5 4) (cachedGrid 5 4) base5_4 &&
      basicTree 5 4 base5_4) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_4 : Prepared 5 4 := Or.inr ⟨base5_4,init5_4⟩
def base5_5 : Nat := baseWord 5 5
theorem init5_5 : initialOK (boxAt 5 5) (cachedGrid 5 5) base5_5 = true ∧
    basicTree 5 5 base5_5 = true := by
  have h : (initialOK (boxAt 5 5) (cachedGrid 5 5) base5_5 &&
      basicTree 5 5 base5_5) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_5 : Prepared 5 5 := Or.inr ⟨base5_5,init5_5⟩
def base5_6 : Nat := baseWord 5 6
theorem init5_6 : initialOK (boxAt 5 6) (cachedGrid 5 6) base5_6 = true ∧
    basicTree 5 6 base5_6 = true := by
  have h : (initialOK (boxAt 5 6) (cachedGrid 5 6) base5_6 &&
      basicTree 5 6 base5_6) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_6 : Prepared 5 6 := Or.inr ⟨base5_6,init5_6⟩
def base5_7 : Nat := baseWord 5 7
theorem init5_7 : initialOK (boxAt 5 7) (cachedGrid 5 7) base5_7 = true ∧
    basicTree 5 7 base5_7 = true := by
  have h : (initialOK (boxAt 5 7) (cachedGrid 5 7) base5_7 &&
      basicTree 5 7 base5_7) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_7 : Prepared 5 7 := Or.inr ⟨base5_7,init5_7⟩
def base5_8 : Nat := baseWord 5 8
theorem init5_8 : initialOK (boxAt 5 8) (cachedGrid 5 8) base5_8 = true ∧
    basicTree 5 8 base5_8 = true := by
  have h : (initialOK (boxAt 5 8) (cachedGrid 5 8) base5_8 &&
      basicTree 5 8 base5_8) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_8 : Prepared 5 8 := Or.inr ⟨base5_8,init5_8⟩
def base5_9 : Nat := baseWord 5 9
theorem init5_9 : initialOK (boxAt 5 9) (cachedGrid 5 9) base5_9 = true ∧
    basicTree 5 9 base5_9 = true := by
  have h : (initialOK (boxAt 5 9) (cachedGrid 5 9) base5_9 &&
      basicTree 5 9 base5_9) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_9 : Prepared 5 9 := Or.inr ⟨base5_9,init5_9⟩
def base5_10 : Nat := baseWord 5 10
theorem init5_10 : initialOK (boxAt 5 10) (cachedGrid 5 10) base5_10 = true ∧
    basicTree 5 10 base5_10 = true := by
  have h : (initialOK (boxAt 5 10) (cachedGrid 5 10) base5_10 &&
      basicTree 5 10 base5_10) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_10 : Prepared 5 10 := Or.inr ⟨base5_10,init5_10⟩
def base5_11 : Nat := baseWord 5 11
theorem init5_11 : initialOK (boxAt 5 11) (cachedGrid 5 11) base5_11 = true ∧
    basicTree 5 11 base5_11 = true := by
  have h : (initialOK (boxAt 5 11) (cachedGrid 5 11) base5_11 &&
      basicTree 5 11 base5_11) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_11 : Prepared 5 11 := Or.inr ⟨base5_11,init5_11⟩
def base5_12 : Nat := baseWord 5 12
theorem init5_12 : initialOK (boxAt 5 12) (cachedGrid 5 12) base5_12 = true ∧
    basicTree 5 12 base5_12 = true := by
  have h : (initialOK (boxAt 5 12) (cachedGrid 5 12) base5_12 &&
      basicTree 5 12 base5_12) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_12 : Prepared 5 12 := Or.inr ⟨base5_12,init5_12⟩
def base5_13 : Nat := baseWord 5 13
theorem init5_13 : initialOK (boxAt 5 13) (cachedGrid 5 13) base5_13 = true ∧
    basicTree 5 13 base5_13 = true := by
  have h : (initialOK (boxAt 5 13) (cachedGrid 5 13) base5_13 &&
      basicTree 5 13 base5_13) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_13 : Prepared 5 13 := Or.inr ⟨base5_13,init5_13⟩
def base5_14 : Nat := baseWord 5 14
theorem init5_14 : initialOK (boxAt 5 14) (cachedGrid 5 14) base5_14 = true ∧
    basicTree 5 14 base5_14 = true := by
  have h : (initialOK (boxAt 5 14) (cachedGrid 5 14) base5_14 &&
      basicTree 5 14 base5_14) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_14 : Prepared 5 14 := Or.inr ⟨base5_14,init5_14⟩
def base5_15 : Nat := baseWord 5 15
theorem init5_15 : initialOK (boxAt 5 15) (cachedGrid 5 15) base5_15 = true ∧
    basicTree 5 15 base5_15 = true := by
  have h : (initialOK (boxAt 5 15) (cachedGrid 5 15) base5_15 &&
      basicTree 5 15 base5_15) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_15 : Prepared 5 15 := Or.inr ⟨base5_15,init5_15⟩

end Stage8Universal.D512
