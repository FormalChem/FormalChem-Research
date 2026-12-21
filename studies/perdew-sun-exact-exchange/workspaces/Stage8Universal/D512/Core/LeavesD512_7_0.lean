import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_0 : Nat := baseWord 7 0
theorem init7_0 : initialOK (boxAt 7 0) (cachedGrid 7 0) base7_0 = true ∧
    basicTree 7 0 base7_0 = true := by
  have h : (initialOK (boxAt 7 0) (cachedGrid 7 0) base7_0 &&
      basicTree 7 0 base7_0) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_0 : Prepared 7 0 := Or.inr ⟨base7_0,init7_0⟩
def base7_1 : Nat := baseWord 7 1
theorem init7_1 : initialOK (boxAt 7 1) (cachedGrid 7 1) base7_1 = true ∧
    basicTree 7 1 base7_1 = true := by
  have h : (initialOK (boxAt 7 1) (cachedGrid 7 1) base7_1 &&
      basicTree 7 1 base7_1) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_1 : Prepared 7 1 := Or.inr ⟨base7_1,init7_1⟩
def base7_2 : Nat := baseWord 7 2
theorem init7_2 : initialOK (boxAt 7 2) (cachedGrid 7 2) base7_2 = true ∧
    basicTree 7 2 base7_2 = true := by
  have h : (initialOK (boxAt 7 2) (cachedGrid 7 2) base7_2 &&
      basicTree 7 2 base7_2) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_2 : Prepared 7 2 := Or.inr ⟨base7_2,init7_2⟩
def base7_3 : Nat := baseWord 7 3
theorem init7_3 : initialOK (boxAt 7 3) (cachedGrid 7 3) base7_3 = true ∧
    basicTree 7 3 base7_3 = true := by
  have h : (initialOK (boxAt 7 3) (cachedGrid 7 3) base7_3 &&
      basicTree 7 3 base7_3) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_3 : Prepared 7 3 := Or.inr ⟨base7_3,init7_3⟩
def base7_4 : Nat := baseWord 7 4
theorem init7_4 : initialOK (boxAt 7 4) (cachedGrid 7 4) base7_4 = true ∧
    basicTree 7 4 base7_4 = true := by
  have h : (initialOK (boxAt 7 4) (cachedGrid 7 4) base7_4 &&
      basicTree 7 4 base7_4) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_4 : Prepared 7 4 := Or.inr ⟨base7_4,init7_4⟩
def base7_5 : Nat := baseWord 7 5
theorem init7_5 : initialOK (boxAt 7 5) (cachedGrid 7 5) base7_5 = true ∧
    basicTree 7 5 base7_5 = true := by
  have h : (initialOK (boxAt 7 5) (cachedGrid 7 5) base7_5 &&
      basicTree 7 5 base7_5) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_5 : Prepared 7 5 := Or.inr ⟨base7_5,init7_5⟩
def base7_6 : Nat := baseWord 7 6
theorem init7_6 : initialOK (boxAt 7 6) (cachedGrid 7 6) base7_6 = true ∧
    basicTree 7 6 base7_6 = true := by
  have h : (initialOK (boxAt 7 6) (cachedGrid 7 6) base7_6 &&
      basicTree 7 6 base7_6) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_6 : Prepared 7 6 := Or.inr ⟨base7_6,init7_6⟩
def base7_7 : Nat := baseWord 7 7
theorem init7_7 : initialOK (boxAt 7 7) (cachedGrid 7 7) base7_7 = true ∧
    basicTree 7 7 base7_7 = true := by
  have h : (initialOK (boxAt 7 7) (cachedGrid 7 7) base7_7 &&
      basicTree 7 7 base7_7) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_7 : Prepared 7 7 := Or.inr ⟨base7_7,init7_7⟩
def base7_8 : Nat := baseWord 7 8
theorem init7_8 : initialOK (boxAt 7 8) (cachedGrid 7 8) base7_8 = true ∧
    basicTree 7 8 base7_8 = true := by
  have h : (initialOK (boxAt 7 8) (cachedGrid 7 8) base7_8 &&
      basicTree 7 8 base7_8) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_8 : Prepared 7 8 := Or.inr ⟨base7_8,init7_8⟩
def base7_9 : Nat := baseWord 7 9
theorem init7_9 : initialOK (boxAt 7 9) (cachedGrid 7 9) base7_9 = true ∧
    basicTree 7 9 base7_9 = true := by
  have h : (initialOK (boxAt 7 9) (cachedGrid 7 9) base7_9 &&
      basicTree 7 9 base7_9) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_9 : Prepared 7 9 := Or.inr ⟨base7_9,init7_9⟩
def base7_10 : Nat := baseWord 7 10
theorem init7_10 : initialOK (boxAt 7 10) (cachedGrid 7 10) base7_10 = true ∧
    basicTree 7 10 base7_10 = true := by
  have h : (initialOK (boxAt 7 10) (cachedGrid 7 10) base7_10 &&
      basicTree 7 10 base7_10) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_10 : Prepared 7 10 := Or.inr ⟨base7_10,init7_10⟩
def base7_11 : Nat := baseWord 7 11
theorem init7_11 : initialOK (boxAt 7 11) (cachedGrid 7 11) base7_11 = true ∧
    basicTree 7 11 base7_11 = true := by
  have h : (initialOK (boxAt 7 11) (cachedGrid 7 11) base7_11 &&
      basicTree 7 11 base7_11) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_11 : Prepared 7 11 := Or.inr ⟨base7_11,init7_11⟩
def base7_12 : Nat := baseWord 7 12
theorem init7_12 : initialOK (boxAt 7 12) (cachedGrid 7 12) base7_12 = true ∧
    basicTree 7 12 base7_12 = true := by
  have h : (initialOK (boxAt 7 12) (cachedGrid 7 12) base7_12 &&
      basicTree 7 12 base7_12) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_12 : Prepared 7 12 := Or.inr ⟨base7_12,init7_12⟩
def base7_13 : Nat := baseWord 7 13
theorem init7_13 : initialOK (boxAt 7 13) (cachedGrid 7 13) base7_13 = true ∧
    basicTree 7 13 base7_13 = true := by
  have h : (initialOK (boxAt 7 13) (cachedGrid 7 13) base7_13 &&
      basicTree 7 13 base7_13) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_13 : Prepared 7 13 := Or.inr ⟨base7_13,init7_13⟩
def base7_14 : Nat := baseWord 7 14
theorem init7_14 : initialOK (boxAt 7 14) (cachedGrid 7 14) base7_14 = true ∧
    basicTree 7 14 base7_14 = true := by
  have h : (initialOK (boxAt 7 14) (cachedGrid 7 14) base7_14 &&
      basicTree 7 14 base7_14) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_14 : Prepared 7 14 := Or.inr ⟨base7_14,init7_14⟩
def base7_15 : Nat := baseWord 7 15
theorem init7_15 : initialOK (boxAt 7 15) (cachedGrid 7 15) base7_15 = true ∧
    basicTree 7 15 base7_15 = true := by
  have h : (initialOK (boxAt 7 15) (cachedGrid 7 15) base7_15 &&
      basicTree 7 15 base7_15) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_15 : Prepared 7 15 := Or.inr ⟨base7_15,init7_15⟩

end Stage8Universal.D512
