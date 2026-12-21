import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base36_0 : Nat := baseWord 36 0
theorem init36_0 : initialOK (boxAt 36 0) (cachedGrid 36 0) base36_0 = true ∧
    basicTree 36 0 base36_0 = true := by
  have h : (initialOK (boxAt 36 0) (cachedGrid 36 0) base36_0 &&
      basicTree 36 0 base36_0) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_0 : Prepared 36 0 := Or.inr ⟨base36_0,init36_0⟩
def base36_1 : Nat := baseWord 36 1
theorem init36_1 : initialOK (boxAt 36 1) (cachedGrid 36 1) base36_1 = true ∧
    basicTree 36 1 base36_1 = true := by
  have h : (initialOK (boxAt 36 1) (cachedGrid 36 1) base36_1 &&
      basicTree 36 1 base36_1) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_1 : Prepared 36 1 := Or.inr ⟨base36_1,init36_1⟩
def base36_2 : Nat := baseWord 36 2
theorem init36_2 : initialOK (boxAt 36 2) (cachedGrid 36 2) base36_2 = true ∧
    basicTree 36 2 base36_2 = true := by
  have h : (initialOK (boxAt 36 2) (cachedGrid 36 2) base36_2 &&
      basicTree 36 2 base36_2) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_2 : Prepared 36 2 := Or.inr ⟨base36_2,init36_2⟩
def base36_3 : Nat := baseWord 36 3
theorem init36_3 : initialOK (boxAt 36 3) (cachedGrid 36 3) base36_3 = true ∧
    basicTree 36 3 base36_3 = true := by
  have h : (initialOK (boxAt 36 3) (cachedGrid 36 3) base36_3 &&
      basicTree 36 3 base36_3) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_3 : Prepared 36 3 := Or.inr ⟨base36_3,init36_3⟩
def base36_4 : Nat := baseWord 36 4
theorem init36_4 : initialOK (boxAt 36 4) (cachedGrid 36 4) base36_4 = true ∧
    basicTree 36 4 base36_4 = true := by
  have h : (initialOK (boxAt 36 4) (cachedGrid 36 4) base36_4 &&
      basicTree 36 4 base36_4) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_4 : Prepared 36 4 := Or.inr ⟨base36_4,init36_4⟩
def base36_5 : Nat := baseWord 36 5
theorem init36_5 : initialOK (boxAt 36 5) (cachedGrid 36 5) base36_5 = true ∧
    basicTree 36 5 base36_5 = true := by
  have h : (initialOK (boxAt 36 5) (cachedGrid 36 5) base36_5 &&
      basicTree 36 5 base36_5) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_5 : Prepared 36 5 := Or.inr ⟨base36_5,init36_5⟩
def base36_6 : Nat := baseWord 36 6
theorem init36_6 : initialOK (boxAt 36 6) (cachedGrid 36 6) base36_6 = true ∧
    basicTree 36 6 base36_6 = true := by
  have h : (initialOK (boxAt 36 6) (cachedGrid 36 6) base36_6 &&
      basicTree 36 6 base36_6) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_6 : Prepared 36 6 := Or.inr ⟨base36_6,init36_6⟩
def base36_7 : Nat := baseWord 36 7
theorem init36_7 : initialOK (boxAt 36 7) (cachedGrid 36 7) base36_7 = true ∧
    basicTree 36 7 base36_7 = true := by
  have h : (initialOK (boxAt 36 7) (cachedGrid 36 7) base36_7 &&
      basicTree 36 7 base36_7) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_7 : Prepared 36 7 := Or.inr ⟨base36_7,init36_7⟩
def base36_8 : Nat := baseWord 36 8
theorem init36_8 : initialOK (boxAt 36 8) (cachedGrid 36 8) base36_8 = true ∧
    basicTree 36 8 base36_8 = true := by
  have h : (initialOK (boxAt 36 8) (cachedGrid 36 8) base36_8 &&
      basicTree 36 8 base36_8) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_8 : Prepared 36 8 := Or.inr ⟨base36_8,init36_8⟩
def base36_9 : Nat := baseWord 36 9
theorem init36_9 : initialOK (boxAt 36 9) (cachedGrid 36 9) base36_9 = true ∧
    basicTree 36 9 base36_9 = true := by
  have h : (initialOK (boxAt 36 9) (cachedGrid 36 9) base36_9 &&
      basicTree 36 9 base36_9) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_9 : Prepared 36 9 := Or.inr ⟨base36_9,init36_9⟩
def base36_10 : Nat := baseWord 36 10
theorem init36_10 : initialOK (boxAt 36 10) (cachedGrid 36 10) base36_10 = true ∧
    basicTree 36 10 base36_10 = true := by
  have h : (initialOK (boxAt 36 10) (cachedGrid 36 10) base36_10 &&
      basicTree 36 10 base36_10) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_10 : Prepared 36 10 := Or.inr ⟨base36_10,init36_10⟩
def base36_11 : Nat := baseWord 36 11
theorem init36_11 : initialOK (boxAt 36 11) (cachedGrid 36 11) base36_11 = true ∧
    basicTree 36 11 base36_11 = true := by
  have h : (initialOK (boxAt 36 11) (cachedGrid 36 11) base36_11 &&
      basicTree 36 11 base36_11) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_11 : Prepared 36 11 := Or.inr ⟨base36_11,init36_11⟩
def base36_12 : Nat := baseWord 36 12
theorem init36_12 : initialOK (boxAt 36 12) (cachedGrid 36 12) base36_12 = true ∧
    basicTree 36 12 base36_12 = true := by
  have h : (initialOK (boxAt 36 12) (cachedGrid 36 12) base36_12 &&
      basicTree 36 12 base36_12) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_12 : Prepared 36 12 := Or.inr ⟨base36_12,init36_12⟩
def base36_13 : Nat := baseWord 36 13
theorem init36_13 : initialOK (boxAt 36 13) (cachedGrid 36 13) base36_13 = true ∧
    basicTree 36 13 base36_13 = true := by
  have h : (initialOK (boxAt 36 13) (cachedGrid 36 13) base36_13 &&
      basicTree 36 13 base36_13) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_13 : Prepared 36 13 := Or.inr ⟨base36_13,init36_13⟩
def base36_14 : Nat := baseWord 36 14
theorem init36_14 : initialOK (boxAt 36 14) (cachedGrid 36 14) base36_14 = true ∧
    basicTree 36 14 base36_14 = true := by
  have h : (initialOK (boxAt 36 14) (cachedGrid 36 14) base36_14 &&
      basicTree 36 14 base36_14) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_14 : Prepared 36 14 := Or.inr ⟨base36_14,init36_14⟩
def base36_15 : Nat := baseWord 36 15
theorem init36_15 : initialOK (boxAt 36 15) (cachedGrid 36 15) base36_15 = true ∧
    basicTree 36 15 base36_15 = true := by
  have h : (initialOK (boxAt 36 15) (cachedGrid 36 15) base36_15 &&
      basicTree 36 15 base36_15) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_15 : Prepared 36 15 := Or.inr ⟨base36_15,init36_15⟩

end Stage8Universal.D512
