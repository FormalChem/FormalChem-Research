import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_16 : Nat := baseWord 9 16
theorem init9_16 : initialOK (boxAt 9 16) (cachedGrid 9 16) base9_16 = true ∧
    basicTree 9 16 base9_16 = true := by
  have h : (initialOK (boxAt 9 16) (cachedGrid 9 16) base9_16 &&
      basicTree 9 16 base9_16) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_16 : Prepared 9 16 := Or.inr ⟨base9_16,init9_16⟩
def base9_17 : Nat := baseWord 9 17
theorem init9_17 : initialOK (boxAt 9 17) (cachedGrid 9 17) base9_17 = true ∧
    basicTree 9 17 base9_17 = true := by
  have h : (initialOK (boxAt 9 17) (cachedGrid 9 17) base9_17 &&
      basicTree 9 17 base9_17) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_17 : Prepared 9 17 := Or.inr ⟨base9_17,init9_17⟩
def base9_18 : Nat := baseWord 9 18
theorem init9_18 : initialOK (boxAt 9 18) (cachedGrid 9 18) base9_18 = true ∧
    basicTree 9 18 base9_18 = true := by
  have h : (initialOK (boxAt 9 18) (cachedGrid 9 18) base9_18 &&
      basicTree 9 18 base9_18) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_18 : Prepared 9 18 := Or.inr ⟨base9_18,init9_18⟩
def base9_19 : Nat := baseWord 9 19
theorem init9_19 : initialOK (boxAt 9 19) (cachedGrid 9 19) base9_19 = true ∧
    basicTree 9 19 base9_19 = true := by
  have h : (initialOK (boxAt 9 19) (cachedGrid 9 19) base9_19 &&
      basicTree 9 19 base9_19) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_19 : Prepared 9 19 := Or.inr ⟨base9_19,init9_19⟩
def base9_20 : Nat := baseWord 9 20
theorem init9_20 : initialOK (boxAt 9 20) (cachedGrid 9 20) base9_20 = true ∧
    basicTree 9 20 base9_20 = true := by
  have h : (initialOK (boxAt 9 20) (cachedGrid 9 20) base9_20 &&
      basicTree 9 20 base9_20) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_20 : Prepared 9 20 := Or.inr ⟨base9_20,init9_20⟩
def base9_21 : Nat := baseWord 9 21
theorem init9_21 : initialOK (boxAt 9 21) (cachedGrid 9 21) base9_21 = true ∧
    basicTree 9 21 base9_21 = true := by
  have h : (initialOK (boxAt 9 21) (cachedGrid 9 21) base9_21 &&
      basicTree 9 21 base9_21) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_21 : Prepared 9 21 := Or.inr ⟨base9_21,init9_21⟩
def base9_22 : Nat := baseWord 9 22
theorem init9_22 : initialOK (boxAt 9 22) (cachedGrid 9 22) base9_22 = true ∧
    basicTree 9 22 base9_22 = true := by
  have h : (initialOK (boxAt 9 22) (cachedGrid 9 22) base9_22 &&
      basicTree 9 22 base9_22) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_22 : Prepared 9 22 := Or.inr ⟨base9_22,init9_22⟩
def base9_23 : Nat := baseWord 9 23
theorem init9_23 : initialOK (boxAt 9 23) (cachedGrid 9 23) base9_23 = true ∧
    basicTree 9 23 base9_23 = true := by
  have h : (initialOK (boxAt 9 23) (cachedGrid 9 23) base9_23 &&
      basicTree 9 23 base9_23) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_23 : Prepared 9 23 := Or.inr ⟨base9_23,init9_23⟩
def base9_24 : Nat := baseWord 9 24
theorem init9_24 : initialOK (boxAt 9 24) (cachedGrid 9 24) base9_24 = true ∧
    basicTree 9 24 base9_24 = true := by
  have h : (initialOK (boxAt 9 24) (cachedGrid 9 24) base9_24 &&
      basicTree 9 24 base9_24) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_24 : Prepared 9 24 := Or.inr ⟨base9_24,init9_24⟩
def base9_25 : Nat := baseWord 9 25
theorem init9_25 : initialOK (boxAt 9 25) (cachedGrid 9 25) base9_25 = true ∧
    basicTree 9 25 base9_25 = true := by
  have h : (initialOK (boxAt 9 25) (cachedGrid 9 25) base9_25 &&
      basicTree 9 25 base9_25) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_25 : Prepared 9 25 := Or.inr ⟨base9_25,init9_25⟩
def base9_26 : Nat := baseWord 9 26
theorem init9_26 : initialOK (boxAt 9 26) (cachedGrid 9 26) base9_26 = true ∧
    basicTree 9 26 base9_26 = true := by
  have h : (initialOK (boxAt 9 26) (cachedGrid 9 26) base9_26 &&
      basicTree 9 26 base9_26) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_26 : Prepared 9 26 := Or.inr ⟨base9_26,init9_26⟩
def base9_27 : Nat := baseWord 9 27
theorem init9_27 : initialOK (boxAt 9 27) (cachedGrid 9 27) base9_27 = true ∧
    basicTree 9 27 base9_27 = true := by
  have h : (initialOK (boxAt 9 27) (cachedGrid 9 27) base9_27 &&
      basicTree 9 27 base9_27) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_27 : Prepared 9 27 := Or.inr ⟨base9_27,init9_27⟩
def base9_28 : Nat := baseWord 9 28
theorem init9_28 : initialOK (boxAt 9 28) (cachedGrid 9 28) base9_28 = true ∧
    basicTree 9 28 base9_28 = true := by
  have h : (initialOK (boxAt 9 28) (cachedGrid 9 28) base9_28 &&
      basicTree 9 28 base9_28) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_28 : Prepared 9 28 := Or.inr ⟨base9_28,init9_28⟩
def base9_29 : Nat := baseWord 9 29
theorem init9_29 : initialOK (boxAt 9 29) (cachedGrid 9 29) base9_29 = true ∧
    basicTree 9 29 base9_29 = true := by
  have h : (initialOK (boxAt 9 29) (cachedGrid 9 29) base9_29 &&
      basicTree 9 29 base9_29) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_29 : Prepared 9 29 := Or.inr ⟨base9_29,init9_29⟩
def base9_30 : Nat := baseWord 9 30
theorem init9_30 : initialOK (boxAt 9 30) (cachedGrid 9 30) base9_30 = true ∧
    basicTree 9 30 base9_30 = true := by
  have h : (initialOK (boxAt 9 30) (cachedGrid 9 30) base9_30 &&
      basicTree 9 30 base9_30) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_30 : Prepared 9 30 := Or.inr ⟨base9_30,init9_30⟩
def base9_31 : Nat := baseWord 9 31
theorem init9_31 : initialOK (boxAt 9 31) (cachedGrid 9 31) base9_31 = true ∧
    basicTree 9 31 base9_31 = true := by
  have h : (initialOK (boxAt 9 31) (cachedGrid 9 31) base9_31 &&
      basicTree 9 31 base9_31) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_31 : Prepared 9 31 := Or.inr ⟨base9_31,init9_31⟩

end Stage8Universal.D512
