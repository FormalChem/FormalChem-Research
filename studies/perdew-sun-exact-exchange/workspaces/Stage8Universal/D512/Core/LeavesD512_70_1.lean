import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base70_16 : Nat := baseWord 70 16
theorem init70_16 : initialOK (boxAt 70 16) (cachedGrid 70 16) base70_16 = true ∧
    basicTree 70 16 base70_16 = true := by
  have h : (initialOK (boxAt 70 16) (cachedGrid 70 16) base70_16 &&
      basicTree 70 16 base70_16) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_16 : Prepared 70 16 := Or.inr ⟨base70_16,init70_16⟩
def base70_17 : Nat := baseWord 70 17
theorem init70_17 : initialOK (boxAt 70 17) (cachedGrid 70 17) base70_17 = true ∧
    basicTree 70 17 base70_17 = true := by
  have h : (initialOK (boxAt 70 17) (cachedGrid 70 17) base70_17 &&
      basicTree 70 17 base70_17) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_17 : Prepared 70 17 := Or.inr ⟨base70_17,init70_17⟩
def base70_18 : Nat := baseWord 70 18
theorem init70_18 : initialOK (boxAt 70 18) (cachedGrid 70 18) base70_18 = true ∧
    basicTree 70 18 base70_18 = true := by
  have h : (initialOK (boxAt 70 18) (cachedGrid 70 18) base70_18 &&
      basicTree 70 18 base70_18) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_18 : Prepared 70 18 := Or.inr ⟨base70_18,init70_18⟩
def base70_19 : Nat := baseWord 70 19
theorem init70_19 : initialOK (boxAt 70 19) (cachedGrid 70 19) base70_19 = true ∧
    basicTree 70 19 base70_19 = true := by
  have h : (initialOK (boxAt 70 19) (cachedGrid 70 19) base70_19 &&
      basicTree 70 19 base70_19) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_19 : Prepared 70 19 := Or.inr ⟨base70_19,init70_19⟩
def base70_20 : Nat := baseWord 70 20
theorem init70_20 : initialOK (boxAt 70 20) (cachedGrid 70 20) base70_20 = true ∧
    basicTree 70 20 base70_20 = true := by
  have h : (initialOK (boxAt 70 20) (cachedGrid 70 20) base70_20 &&
      basicTree 70 20 base70_20) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_20 : Prepared 70 20 := Or.inr ⟨base70_20,init70_20⟩
def base70_21 : Nat := baseWord 70 21
theorem init70_21 : initialOK (boxAt 70 21) (cachedGrid 70 21) base70_21 = true ∧
    basicTree 70 21 base70_21 = true := by
  have h : (initialOK (boxAt 70 21) (cachedGrid 70 21) base70_21 &&
      basicTree 70 21 base70_21) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_21 : Prepared 70 21 := Or.inr ⟨base70_21,init70_21⟩
def base70_22 : Nat := baseWord 70 22
theorem init70_22 : initialOK (boxAt 70 22) (cachedGrid 70 22) base70_22 = true ∧
    basicTree 70 22 base70_22 = true := by
  have h : (initialOK (boxAt 70 22) (cachedGrid 70 22) base70_22 &&
      basicTree 70 22 base70_22) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_22 : Prepared 70 22 := Or.inr ⟨base70_22,init70_22⟩
def base70_23 : Nat := baseWord 70 23
theorem init70_23 : initialOK (boxAt 70 23) (cachedGrid 70 23) base70_23 = true ∧
    basicTree 70 23 base70_23 = true := by
  have h : (initialOK (boxAt 70 23) (cachedGrid 70 23) base70_23 &&
      basicTree 70 23 base70_23) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_23 : Prepared 70 23 := Or.inr ⟨base70_23,init70_23⟩
def base70_24 : Nat := baseWord 70 24
theorem init70_24 : initialOK (boxAt 70 24) (cachedGrid 70 24) base70_24 = true ∧
    basicTree 70 24 base70_24 = true := by
  have h : (initialOK (boxAt 70 24) (cachedGrid 70 24) base70_24 &&
      basicTree 70 24 base70_24) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_24 : Prepared 70 24 := Or.inr ⟨base70_24,init70_24⟩
def base70_25 : Nat := baseWord 70 25
theorem init70_25 : initialOK (boxAt 70 25) (cachedGrid 70 25) base70_25 = true ∧
    basicTree 70 25 base70_25 = true := by
  have h : (initialOK (boxAt 70 25) (cachedGrid 70 25) base70_25 &&
      basicTree 70 25 base70_25) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_25 : Prepared 70 25 := Or.inr ⟨base70_25,init70_25⟩
def base70_26 : Nat := baseWord 70 26
theorem init70_26 : initialOK (boxAt 70 26) (cachedGrid 70 26) base70_26 = true ∧
    basicTree 70 26 base70_26 = true := by
  have h : (initialOK (boxAt 70 26) (cachedGrid 70 26) base70_26 &&
      basicTree 70 26 base70_26) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_26 : Prepared 70 26 := Or.inr ⟨base70_26,init70_26⟩
def base70_27 : Nat := baseWord 70 27
theorem init70_27 : initialOK (boxAt 70 27) (cachedGrid 70 27) base70_27 = true ∧
    basicTree 70 27 base70_27 = true := by
  have h : (initialOK (boxAt 70 27) (cachedGrid 70 27) base70_27 &&
      basicTree 70 27 base70_27) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_27 : Prepared 70 27 := Or.inr ⟨base70_27,init70_27⟩
def base70_28 : Nat := baseWord 70 28
theorem init70_28 : initialOK (boxAt 70 28) (cachedGrid 70 28) base70_28 = true ∧
    basicTree 70 28 base70_28 = true := by
  have h : (initialOK (boxAt 70 28) (cachedGrid 70 28) base70_28 &&
      basicTree 70 28 base70_28) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_28 : Prepared 70 28 := Or.inr ⟨base70_28,init70_28⟩
def base70_29 : Nat := baseWord 70 29
theorem init70_29 : initialOK (boxAt 70 29) (cachedGrid 70 29) base70_29 = true ∧
    basicTree 70 29 base70_29 = true := by
  have h : (initialOK (boxAt 70 29) (cachedGrid 70 29) base70_29 &&
      basicTree 70 29 base70_29) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_29 : Prepared 70 29 := Or.inr ⟨base70_29,init70_29⟩
def base70_30 : Nat := baseWord 70 30
theorem init70_30 : initialOK (boxAt 70 30) (cachedGrid 70 30) base70_30 = true ∧
    basicTree 70 30 base70_30 = true := by
  have h : (initialOK (boxAt 70 30) (cachedGrid 70 30) base70_30 &&
      basicTree 70 30 base70_30) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_30 : Prepared 70 30 := Or.inr ⟨base70_30,init70_30⟩
def base70_31 : Nat := baseWord 70 31
theorem init70_31 : initialOK (boxAt 70 31) (cachedGrid 70 31) base70_31 = true ∧
    basicTree 70 31 base70_31 = true := by
  have h : (initialOK (boxAt 70 31) (cachedGrid 70 31) base70_31 &&
      basicTree 70 31 base70_31) = true := by
    rw [basicTree, treeAt_row 70 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep70_31 : Prepared 70 31 := Or.inr ⟨base70_31,init70_31⟩

end Stage8Universal.D512
