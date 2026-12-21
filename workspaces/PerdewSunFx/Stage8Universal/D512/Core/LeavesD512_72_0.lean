import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base72_0 : Nat := baseWord 72 0
theorem init72_0 : initialOK (boxAt 72 0) (cachedGrid 72 0) base72_0 = true ∧
    basicTree 72 0 base72_0 = true := by
  have h : (initialOK (boxAt 72 0) (cachedGrid 72 0) base72_0 &&
      basicTree 72 0 base72_0) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_0 : Prepared 72 0 := Or.inr ⟨base72_0,init72_0⟩
def base72_1 : Nat := baseWord 72 1
theorem init72_1 : initialOK (boxAt 72 1) (cachedGrid 72 1) base72_1 = true ∧
    basicTree 72 1 base72_1 = true := by
  have h : (initialOK (boxAt 72 1) (cachedGrid 72 1) base72_1 &&
      basicTree 72 1 base72_1) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_1 : Prepared 72 1 := Or.inr ⟨base72_1,init72_1⟩
def base72_2 : Nat := baseWord 72 2
theorem init72_2 : initialOK (boxAt 72 2) (cachedGrid 72 2) base72_2 = true ∧
    basicTree 72 2 base72_2 = true := by
  have h : (initialOK (boxAt 72 2) (cachedGrid 72 2) base72_2 &&
      basicTree 72 2 base72_2) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_2 : Prepared 72 2 := Or.inr ⟨base72_2,init72_2⟩
def base72_3 : Nat := baseWord 72 3
theorem init72_3 : initialOK (boxAt 72 3) (cachedGrid 72 3) base72_3 = true ∧
    basicTree 72 3 base72_3 = true := by
  have h : (initialOK (boxAt 72 3) (cachedGrid 72 3) base72_3 &&
      basicTree 72 3 base72_3) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_3 : Prepared 72 3 := Or.inr ⟨base72_3,init72_3⟩
def base72_4 : Nat := baseWord 72 4
theorem init72_4 : initialOK (boxAt 72 4) (cachedGrid 72 4) base72_4 = true ∧
    basicTree 72 4 base72_4 = true := by
  have h : (initialOK (boxAt 72 4) (cachedGrid 72 4) base72_4 &&
      basicTree 72 4 base72_4) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_4 : Prepared 72 4 := Or.inr ⟨base72_4,init72_4⟩
def base72_5 : Nat := baseWord 72 5
theorem init72_5 : initialOK (boxAt 72 5) (cachedGrid 72 5) base72_5 = true ∧
    basicTree 72 5 base72_5 = true := by
  have h : (initialOK (boxAt 72 5) (cachedGrid 72 5) base72_5 &&
      basicTree 72 5 base72_5) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_5 : Prepared 72 5 := Or.inr ⟨base72_5,init72_5⟩
def base72_6 : Nat := baseWord 72 6
theorem init72_6 : initialOK (boxAt 72 6) (cachedGrid 72 6) base72_6 = true ∧
    basicTree 72 6 base72_6 = true := by
  have h : (initialOK (boxAt 72 6) (cachedGrid 72 6) base72_6 &&
      basicTree 72 6 base72_6) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_6 : Prepared 72 6 := Or.inr ⟨base72_6,init72_6⟩
def base72_7 : Nat := baseWord 72 7
theorem init72_7 : initialOK (boxAt 72 7) (cachedGrid 72 7) base72_7 = true ∧
    basicTree 72 7 base72_7 = true := by
  have h : (initialOK (boxAt 72 7) (cachedGrid 72 7) base72_7 &&
      basicTree 72 7 base72_7) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_7 : Prepared 72 7 := Or.inr ⟨base72_7,init72_7⟩
def base72_8 : Nat := baseWord 72 8
theorem init72_8 : initialOK (boxAt 72 8) (cachedGrid 72 8) base72_8 = true ∧
    basicTree 72 8 base72_8 = true := by
  have h : (initialOK (boxAt 72 8) (cachedGrid 72 8) base72_8 &&
      basicTree 72 8 base72_8) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_8 : Prepared 72 8 := Or.inr ⟨base72_8,init72_8⟩
def base72_9 : Nat := baseWord 72 9
theorem init72_9 : initialOK (boxAt 72 9) (cachedGrid 72 9) base72_9 = true ∧
    basicTree 72 9 base72_9 = true := by
  have h : (initialOK (boxAt 72 9) (cachedGrid 72 9) base72_9 &&
      basicTree 72 9 base72_9) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_9 : Prepared 72 9 := Or.inr ⟨base72_9,init72_9⟩
def base72_10 : Nat := baseWord 72 10
theorem init72_10 : initialOK (boxAt 72 10) (cachedGrid 72 10) base72_10 = true ∧
    basicTree 72 10 base72_10 = true := by
  have h : (initialOK (boxAt 72 10) (cachedGrid 72 10) base72_10 &&
      basicTree 72 10 base72_10) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_10 : Prepared 72 10 := Or.inr ⟨base72_10,init72_10⟩
def base72_11 : Nat := baseWord 72 11
theorem init72_11 : initialOK (boxAt 72 11) (cachedGrid 72 11) base72_11 = true ∧
    basicTree 72 11 base72_11 = true := by
  have h : (initialOK (boxAt 72 11) (cachedGrid 72 11) base72_11 &&
      basicTree 72 11 base72_11) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_11 : Prepared 72 11 := Or.inr ⟨base72_11,init72_11⟩
def base72_12 : Nat := baseWord 72 12
theorem init72_12 : initialOK (boxAt 72 12) (cachedGrid 72 12) base72_12 = true ∧
    basicTree 72 12 base72_12 = true := by
  have h : (initialOK (boxAt 72 12) (cachedGrid 72 12) base72_12 &&
      basicTree 72 12 base72_12) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_12 : Prepared 72 12 := Or.inr ⟨base72_12,init72_12⟩
def base72_13 : Nat := baseWord 72 13
theorem init72_13 : initialOK (boxAt 72 13) (cachedGrid 72 13) base72_13 = true ∧
    basicTree 72 13 base72_13 = true := by
  have h : (initialOK (boxAt 72 13) (cachedGrid 72 13) base72_13 &&
      basicTree 72 13 base72_13) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_13 : Prepared 72 13 := Or.inr ⟨base72_13,init72_13⟩
def base72_14 : Nat := baseWord 72 14
theorem init72_14 : initialOK (boxAt 72 14) (cachedGrid 72 14) base72_14 = true ∧
    basicTree 72 14 base72_14 = true := by
  have h : (initialOK (boxAt 72 14) (cachedGrid 72 14) base72_14 &&
      basicTree 72 14 base72_14) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_14 : Prepared 72 14 := Or.inr ⟨base72_14,init72_14⟩
def base72_15 : Nat := baseWord 72 15
theorem init72_15 : initialOK (boxAt 72 15) (cachedGrid 72 15) base72_15 = true ∧
    basicTree 72 15 base72_15 = true := by
  have h : (initialOK (boxAt 72 15) (cachedGrid 72 15) base72_15 &&
      basicTree 72 15 base72_15) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_15 : Prepared 72 15 := Or.inr ⟨base72_15,init72_15⟩

end Stage8Universal.D512
