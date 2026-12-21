import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base82_0 : Nat := baseWord 82 0
theorem init82_0 : initialOK (boxAt 82 0) (cachedGrid 82 0) base82_0 = true ∧
    basicTree 82 0 base82_0 = true := by
  have h : (initialOK (boxAt 82 0) (cachedGrid 82 0) base82_0 &&
      basicTree 82 0 base82_0) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_0 : Prepared 82 0 := Or.inr ⟨base82_0,init82_0⟩
def base82_1 : Nat := baseWord 82 1
theorem init82_1 : initialOK (boxAt 82 1) (cachedGrid 82 1) base82_1 = true ∧
    basicTree 82 1 base82_1 = true := by
  have h : (initialOK (boxAt 82 1) (cachedGrid 82 1) base82_1 &&
      basicTree 82 1 base82_1) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_1 : Prepared 82 1 := Or.inr ⟨base82_1,init82_1⟩
def base82_2 : Nat := baseWord 82 2
theorem init82_2 : initialOK (boxAt 82 2) (cachedGrid 82 2) base82_2 = true ∧
    basicTree 82 2 base82_2 = true := by
  have h : (initialOK (boxAt 82 2) (cachedGrid 82 2) base82_2 &&
      basicTree 82 2 base82_2) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_2 : Prepared 82 2 := Or.inr ⟨base82_2,init82_2⟩
def base82_3 : Nat := baseWord 82 3
theorem init82_3 : initialOK (boxAt 82 3) (cachedGrid 82 3) base82_3 = true ∧
    basicTree 82 3 base82_3 = true := by
  have h : (initialOK (boxAt 82 3) (cachedGrid 82 3) base82_3 &&
      basicTree 82 3 base82_3) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_3 : Prepared 82 3 := Or.inr ⟨base82_3,init82_3⟩
def base82_4 : Nat := baseWord 82 4
theorem init82_4 : initialOK (boxAt 82 4) (cachedGrid 82 4) base82_4 = true ∧
    basicTree 82 4 base82_4 = true := by
  have h : (initialOK (boxAt 82 4) (cachedGrid 82 4) base82_4 &&
      basicTree 82 4 base82_4) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_4 : Prepared 82 4 := Or.inr ⟨base82_4,init82_4⟩
def base82_5 : Nat := baseWord 82 5
theorem init82_5 : initialOK (boxAt 82 5) (cachedGrid 82 5) base82_5 = true ∧
    basicTree 82 5 base82_5 = true := by
  have h : (initialOK (boxAt 82 5) (cachedGrid 82 5) base82_5 &&
      basicTree 82 5 base82_5) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_5 : Prepared 82 5 := Or.inr ⟨base82_5,init82_5⟩
def base82_6 : Nat := baseWord 82 6
theorem init82_6 : initialOK (boxAt 82 6) (cachedGrid 82 6) base82_6 = true ∧
    basicTree 82 6 base82_6 = true := by
  have h : (initialOK (boxAt 82 6) (cachedGrid 82 6) base82_6 &&
      basicTree 82 6 base82_6) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_6 : Prepared 82 6 := Or.inr ⟨base82_6,init82_6⟩
def base82_7 : Nat := baseWord 82 7
theorem init82_7 : initialOK (boxAt 82 7) (cachedGrid 82 7) base82_7 = true ∧
    basicTree 82 7 base82_7 = true := by
  have h : (initialOK (boxAt 82 7) (cachedGrid 82 7) base82_7 &&
      basicTree 82 7 base82_7) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_7 : Prepared 82 7 := Or.inr ⟨base82_7,init82_7⟩
def base82_8 : Nat := baseWord 82 8
theorem init82_8 : initialOK (boxAt 82 8) (cachedGrid 82 8) base82_8 = true ∧
    basicTree 82 8 base82_8 = true := by
  have h : (initialOK (boxAt 82 8) (cachedGrid 82 8) base82_8 &&
      basicTree 82 8 base82_8) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_8 : Prepared 82 8 := Or.inr ⟨base82_8,init82_8⟩
def base82_9 : Nat := baseWord 82 9
theorem init82_9 : initialOK (boxAt 82 9) (cachedGrid 82 9) base82_9 = true ∧
    basicTree 82 9 base82_9 = true := by
  have h : (initialOK (boxAt 82 9) (cachedGrid 82 9) base82_9 &&
      basicTree 82 9 base82_9) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_9 : Prepared 82 9 := Or.inr ⟨base82_9,init82_9⟩
def base82_10 : Nat := baseWord 82 10
theorem init82_10 : initialOK (boxAt 82 10) (cachedGrid 82 10) base82_10 = true ∧
    basicTree 82 10 base82_10 = true := by
  have h : (initialOK (boxAt 82 10) (cachedGrid 82 10) base82_10 &&
      basicTree 82 10 base82_10) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_10 : Prepared 82 10 := Or.inr ⟨base82_10,init82_10⟩
def base82_11 : Nat := baseWord 82 11
theorem init82_11 : initialOK (boxAt 82 11) (cachedGrid 82 11) base82_11 = true ∧
    basicTree 82 11 base82_11 = true := by
  have h : (initialOK (boxAt 82 11) (cachedGrid 82 11) base82_11 &&
      basicTree 82 11 base82_11) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_11 : Prepared 82 11 := Or.inr ⟨base82_11,init82_11⟩
def base82_12 : Nat := baseWord 82 12
theorem init82_12 : initialOK (boxAt 82 12) (cachedGrid 82 12) base82_12 = true ∧
    basicTree 82 12 base82_12 = true := by
  have h : (initialOK (boxAt 82 12) (cachedGrid 82 12) base82_12 &&
      basicTree 82 12 base82_12) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_12 : Prepared 82 12 := Or.inr ⟨base82_12,init82_12⟩
def base82_13 : Nat := baseWord 82 13
theorem init82_13 : initialOK (boxAt 82 13) (cachedGrid 82 13) base82_13 = true ∧
    basicTree 82 13 base82_13 = true := by
  have h : (initialOK (boxAt 82 13) (cachedGrid 82 13) base82_13 &&
      basicTree 82 13 base82_13) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_13 : Prepared 82 13 := Or.inr ⟨base82_13,init82_13⟩
def base82_14 : Nat := baseWord 82 14
theorem init82_14 : initialOK (boxAt 82 14) (cachedGrid 82 14) base82_14 = true ∧
    basicTree 82 14 base82_14 = true := by
  have h : (initialOK (boxAt 82 14) (cachedGrid 82 14) base82_14 &&
      basicTree 82 14 base82_14) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_14 : Prepared 82 14 := Or.inr ⟨base82_14,init82_14⟩
def base82_15 : Nat := baseWord 82 15
theorem init82_15 : initialOK (boxAt 82 15) (cachedGrid 82 15) base82_15 = true ∧
    basicTree 82 15 base82_15 = true := by
  have h : (initialOK (boxAt 82 15) (cachedGrid 82 15) base82_15 &&
      basicTree 82 15 base82_15) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_15 : Prepared 82 15 := Or.inr ⟨base82_15,init82_15⟩

end Stage8Universal.D512
