import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_0 : Nat := baseWord 6 0
theorem init6_0 : initialOK (boxAt 6 0) (cachedGrid 6 0) base6_0 = true ∧
    basicTree 6 0 base6_0 = true := by
  have h : (initialOK (boxAt 6 0) (cachedGrid 6 0) base6_0 &&
      basicTree 6 0 base6_0) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_0 : Prepared 6 0 := Or.inr ⟨base6_0,init6_0⟩
def base6_1 : Nat := baseWord 6 1
theorem init6_1 : initialOK (boxAt 6 1) (cachedGrid 6 1) base6_1 = true ∧
    basicTree 6 1 base6_1 = true := by
  have h : (initialOK (boxAt 6 1) (cachedGrid 6 1) base6_1 &&
      basicTree 6 1 base6_1) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_1 : Prepared 6 1 := Or.inr ⟨base6_1,init6_1⟩
def base6_2 : Nat := baseWord 6 2
theorem init6_2 : initialOK (boxAt 6 2) (cachedGrid 6 2) base6_2 = true ∧
    basicTree 6 2 base6_2 = true := by
  have h : (initialOK (boxAt 6 2) (cachedGrid 6 2) base6_2 &&
      basicTree 6 2 base6_2) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_2 : Prepared 6 2 := Or.inr ⟨base6_2,init6_2⟩
def base6_3 : Nat := baseWord 6 3
theorem init6_3 : initialOK (boxAt 6 3) (cachedGrid 6 3) base6_3 = true ∧
    basicTree 6 3 base6_3 = true := by
  have h : (initialOK (boxAt 6 3) (cachedGrid 6 3) base6_3 &&
      basicTree 6 3 base6_3) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_3 : Prepared 6 3 := Or.inr ⟨base6_3,init6_3⟩
def base6_4 : Nat := baseWord 6 4
theorem init6_4 : initialOK (boxAt 6 4) (cachedGrid 6 4) base6_4 = true ∧
    basicTree 6 4 base6_4 = true := by
  have h : (initialOK (boxAt 6 4) (cachedGrid 6 4) base6_4 &&
      basicTree 6 4 base6_4) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_4 : Prepared 6 4 := Or.inr ⟨base6_4,init6_4⟩
def base6_5 : Nat := baseWord 6 5
theorem init6_5 : initialOK (boxAt 6 5) (cachedGrid 6 5) base6_5 = true ∧
    basicTree 6 5 base6_5 = true := by
  have h : (initialOK (boxAt 6 5) (cachedGrid 6 5) base6_5 &&
      basicTree 6 5 base6_5) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_5 : Prepared 6 5 := Or.inr ⟨base6_5,init6_5⟩
def base6_6 : Nat := baseWord 6 6
theorem init6_6 : initialOK (boxAt 6 6) (cachedGrid 6 6) base6_6 = true ∧
    basicTree 6 6 base6_6 = true := by
  have h : (initialOK (boxAt 6 6) (cachedGrid 6 6) base6_6 &&
      basicTree 6 6 base6_6) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_6 : Prepared 6 6 := Or.inr ⟨base6_6,init6_6⟩
def base6_7 : Nat := baseWord 6 7
theorem init6_7 : initialOK (boxAt 6 7) (cachedGrid 6 7) base6_7 = true ∧
    basicTree 6 7 base6_7 = true := by
  have h : (initialOK (boxAt 6 7) (cachedGrid 6 7) base6_7 &&
      basicTree 6 7 base6_7) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_7 : Prepared 6 7 := Or.inr ⟨base6_7,init6_7⟩
def base6_8 : Nat := baseWord 6 8
theorem init6_8 : initialOK (boxAt 6 8) (cachedGrid 6 8) base6_8 = true ∧
    basicTree 6 8 base6_8 = true := by
  have h : (initialOK (boxAt 6 8) (cachedGrid 6 8) base6_8 &&
      basicTree 6 8 base6_8) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_8 : Prepared 6 8 := Or.inr ⟨base6_8,init6_8⟩
def base6_9 : Nat := baseWord 6 9
theorem init6_9 : initialOK (boxAt 6 9) (cachedGrid 6 9) base6_9 = true ∧
    basicTree 6 9 base6_9 = true := by
  have h : (initialOK (boxAt 6 9) (cachedGrid 6 9) base6_9 &&
      basicTree 6 9 base6_9) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_9 : Prepared 6 9 := Or.inr ⟨base6_9,init6_9⟩
def base6_10 : Nat := baseWord 6 10
theorem init6_10 : initialOK (boxAt 6 10) (cachedGrid 6 10) base6_10 = true ∧
    basicTree 6 10 base6_10 = true := by
  have h : (initialOK (boxAt 6 10) (cachedGrid 6 10) base6_10 &&
      basicTree 6 10 base6_10) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_10 : Prepared 6 10 := Or.inr ⟨base6_10,init6_10⟩
def base6_11 : Nat := baseWord 6 11
theorem init6_11 : initialOK (boxAt 6 11) (cachedGrid 6 11) base6_11 = true ∧
    basicTree 6 11 base6_11 = true := by
  have h : (initialOK (boxAt 6 11) (cachedGrid 6 11) base6_11 &&
      basicTree 6 11 base6_11) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_11 : Prepared 6 11 := Or.inr ⟨base6_11,init6_11⟩
def base6_12 : Nat := baseWord 6 12
theorem init6_12 : initialOK (boxAt 6 12) (cachedGrid 6 12) base6_12 = true ∧
    basicTree 6 12 base6_12 = true := by
  have h : (initialOK (boxAt 6 12) (cachedGrid 6 12) base6_12 &&
      basicTree 6 12 base6_12) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_12 : Prepared 6 12 := Or.inr ⟨base6_12,init6_12⟩
def base6_13 : Nat := baseWord 6 13
theorem init6_13 : initialOK (boxAt 6 13) (cachedGrid 6 13) base6_13 = true ∧
    basicTree 6 13 base6_13 = true := by
  have h : (initialOK (boxAt 6 13) (cachedGrid 6 13) base6_13 &&
      basicTree 6 13 base6_13) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_13 : Prepared 6 13 := Or.inr ⟨base6_13,init6_13⟩
def base6_14 : Nat := baseWord 6 14
theorem init6_14 : initialOK (boxAt 6 14) (cachedGrid 6 14) base6_14 = true ∧
    basicTree 6 14 base6_14 = true := by
  have h : (initialOK (boxAt 6 14) (cachedGrid 6 14) base6_14 &&
      basicTree 6 14 base6_14) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_14 : Prepared 6 14 := Or.inr ⟨base6_14,init6_14⟩
def base6_15 : Nat := baseWord 6 15
theorem init6_15 : initialOK (boxAt 6 15) (cachedGrid 6 15) base6_15 = true ∧
    basicTree 6 15 base6_15 = true := by
  have h : (initialOK (boxAt 6 15) (cachedGrid 6 15) base6_15 &&
      basicTree 6 15 base6_15) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_15 : Prepared 6 15 := Or.inr ⟨base6_15,init6_15⟩

end Stage8Universal.D512
