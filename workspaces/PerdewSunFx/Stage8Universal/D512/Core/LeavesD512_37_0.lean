import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base37_0 : Nat := baseWord 37 0
theorem init37_0 : initialOK (boxAt 37 0) (cachedGrid 37 0) base37_0 = true ∧
    basicTree 37 0 base37_0 = true := by
  have h : (initialOK (boxAt 37 0) (cachedGrid 37 0) base37_0 &&
      basicTree 37 0 base37_0) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_0 : Prepared 37 0 := Or.inr ⟨base37_0,init37_0⟩
def base37_1 : Nat := baseWord 37 1
theorem init37_1 : initialOK (boxAt 37 1) (cachedGrid 37 1) base37_1 = true ∧
    basicTree 37 1 base37_1 = true := by
  have h : (initialOK (boxAt 37 1) (cachedGrid 37 1) base37_1 &&
      basicTree 37 1 base37_1) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_1 : Prepared 37 1 := Or.inr ⟨base37_1,init37_1⟩
def base37_2 : Nat := baseWord 37 2
theorem init37_2 : initialOK (boxAt 37 2) (cachedGrid 37 2) base37_2 = true ∧
    basicTree 37 2 base37_2 = true := by
  have h : (initialOK (boxAt 37 2) (cachedGrid 37 2) base37_2 &&
      basicTree 37 2 base37_2) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_2 : Prepared 37 2 := Or.inr ⟨base37_2,init37_2⟩
def base37_3 : Nat := baseWord 37 3
theorem init37_3 : initialOK (boxAt 37 3) (cachedGrid 37 3) base37_3 = true ∧
    basicTree 37 3 base37_3 = true := by
  have h : (initialOK (boxAt 37 3) (cachedGrid 37 3) base37_3 &&
      basicTree 37 3 base37_3) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_3 : Prepared 37 3 := Or.inr ⟨base37_3,init37_3⟩
def base37_4 : Nat := baseWord 37 4
theorem init37_4 : initialOK (boxAt 37 4) (cachedGrid 37 4) base37_4 = true ∧
    basicTree 37 4 base37_4 = true := by
  have h : (initialOK (boxAt 37 4) (cachedGrid 37 4) base37_4 &&
      basicTree 37 4 base37_4) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_4 : Prepared 37 4 := Or.inr ⟨base37_4,init37_4⟩
def base37_5 : Nat := baseWord 37 5
theorem init37_5 : initialOK (boxAt 37 5) (cachedGrid 37 5) base37_5 = true ∧
    basicTree 37 5 base37_5 = true := by
  have h : (initialOK (boxAt 37 5) (cachedGrid 37 5) base37_5 &&
      basicTree 37 5 base37_5) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_5 : Prepared 37 5 := Or.inr ⟨base37_5,init37_5⟩
def base37_6 : Nat := baseWord 37 6
theorem init37_6 : initialOK (boxAt 37 6) (cachedGrid 37 6) base37_6 = true ∧
    basicTree 37 6 base37_6 = true := by
  have h : (initialOK (boxAt 37 6) (cachedGrid 37 6) base37_6 &&
      basicTree 37 6 base37_6) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_6 : Prepared 37 6 := Or.inr ⟨base37_6,init37_6⟩
def base37_7 : Nat := baseWord 37 7
theorem init37_7 : initialOK (boxAt 37 7) (cachedGrid 37 7) base37_7 = true ∧
    basicTree 37 7 base37_7 = true := by
  have h : (initialOK (boxAt 37 7) (cachedGrid 37 7) base37_7 &&
      basicTree 37 7 base37_7) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_7 : Prepared 37 7 := Or.inr ⟨base37_7,init37_7⟩
def base37_8 : Nat := baseWord 37 8
theorem init37_8 : initialOK (boxAt 37 8) (cachedGrid 37 8) base37_8 = true ∧
    basicTree 37 8 base37_8 = true := by
  have h : (initialOK (boxAt 37 8) (cachedGrid 37 8) base37_8 &&
      basicTree 37 8 base37_8) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_8 : Prepared 37 8 := Or.inr ⟨base37_8,init37_8⟩
def base37_9 : Nat := baseWord 37 9
theorem init37_9 : initialOK (boxAt 37 9) (cachedGrid 37 9) base37_9 = true ∧
    basicTree 37 9 base37_9 = true := by
  have h : (initialOK (boxAt 37 9) (cachedGrid 37 9) base37_9 &&
      basicTree 37 9 base37_9) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_9 : Prepared 37 9 := Or.inr ⟨base37_9,init37_9⟩
def base37_10 : Nat := baseWord 37 10
theorem init37_10 : initialOK (boxAt 37 10) (cachedGrid 37 10) base37_10 = true ∧
    basicTree 37 10 base37_10 = true := by
  have h : (initialOK (boxAt 37 10) (cachedGrid 37 10) base37_10 &&
      basicTree 37 10 base37_10) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_10 : Prepared 37 10 := Or.inr ⟨base37_10,init37_10⟩
def base37_11 : Nat := baseWord 37 11
theorem init37_11 : initialOK (boxAt 37 11) (cachedGrid 37 11) base37_11 = true ∧
    basicTree 37 11 base37_11 = true := by
  have h : (initialOK (boxAt 37 11) (cachedGrid 37 11) base37_11 &&
      basicTree 37 11 base37_11) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_11 : Prepared 37 11 := Or.inr ⟨base37_11,init37_11⟩
def base37_12 : Nat := baseWord 37 12
theorem init37_12 : initialOK (boxAt 37 12) (cachedGrid 37 12) base37_12 = true ∧
    basicTree 37 12 base37_12 = true := by
  have h : (initialOK (boxAt 37 12) (cachedGrid 37 12) base37_12 &&
      basicTree 37 12 base37_12) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_12 : Prepared 37 12 := Or.inr ⟨base37_12,init37_12⟩
def base37_13 : Nat := baseWord 37 13
theorem init37_13 : initialOK (boxAt 37 13) (cachedGrid 37 13) base37_13 = true ∧
    basicTree 37 13 base37_13 = true := by
  have h : (initialOK (boxAt 37 13) (cachedGrid 37 13) base37_13 &&
      basicTree 37 13 base37_13) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_13 : Prepared 37 13 := Or.inr ⟨base37_13,init37_13⟩
def base37_14 : Nat := baseWord 37 14
theorem init37_14 : initialOK (boxAt 37 14) (cachedGrid 37 14) base37_14 = true ∧
    basicTree 37 14 base37_14 = true := by
  have h : (initialOK (boxAt 37 14) (cachedGrid 37 14) base37_14 &&
      basicTree 37 14 base37_14) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_14 : Prepared 37 14 := Or.inr ⟨base37_14,init37_14⟩
def base37_15 : Nat := baseWord 37 15
theorem init37_15 : initialOK (boxAt 37 15) (cachedGrid 37 15) base37_15 = true ∧
    basicTree 37 15 base37_15 = true := by
  have h : (initialOK (boxAt 37 15) (cachedGrid 37 15) base37_15 &&
      basicTree 37 15 base37_15) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_15 : Prepared 37 15 := Or.inr ⟨base37_15,init37_15⟩

end Stage8Universal.D512
