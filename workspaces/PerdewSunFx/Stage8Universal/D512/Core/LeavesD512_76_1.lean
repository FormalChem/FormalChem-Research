import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base76_16 : Nat := baseWord 76 16
theorem init76_16 : initialOK (boxAt 76 16) (cachedGrid 76 16) base76_16 = true ∧
    basicTree 76 16 base76_16 = true := by
  have h : (initialOK (boxAt 76 16) (cachedGrid 76 16) base76_16 &&
      basicTree 76 16 base76_16) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_16 : Prepared 76 16 := Or.inr ⟨base76_16,init76_16⟩
def base76_17 : Nat := baseWord 76 17
theorem init76_17 : initialOK (boxAt 76 17) (cachedGrid 76 17) base76_17 = true ∧
    basicTree 76 17 base76_17 = true := by
  have h : (initialOK (boxAt 76 17) (cachedGrid 76 17) base76_17 &&
      basicTree 76 17 base76_17) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_17 : Prepared 76 17 := Or.inr ⟨base76_17,init76_17⟩
def base76_18 : Nat := baseWord 76 18
theorem init76_18 : initialOK (boxAt 76 18) (cachedGrid 76 18) base76_18 = true ∧
    basicTree 76 18 base76_18 = true := by
  have h : (initialOK (boxAt 76 18) (cachedGrid 76 18) base76_18 &&
      basicTree 76 18 base76_18) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_18 : Prepared 76 18 := Or.inr ⟨base76_18,init76_18⟩
def base76_19 : Nat := baseWord 76 19
theorem init76_19 : initialOK (boxAt 76 19) (cachedGrid 76 19) base76_19 = true ∧
    basicTree 76 19 base76_19 = true := by
  have h : (initialOK (boxAt 76 19) (cachedGrid 76 19) base76_19 &&
      basicTree 76 19 base76_19) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_19 : Prepared 76 19 := Or.inr ⟨base76_19,init76_19⟩
def base76_20 : Nat := baseWord 76 20
theorem init76_20 : initialOK (boxAt 76 20) (cachedGrid 76 20) base76_20 = true ∧
    basicTree 76 20 base76_20 = true := by
  have h : (initialOK (boxAt 76 20) (cachedGrid 76 20) base76_20 &&
      basicTree 76 20 base76_20) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_20 : Prepared 76 20 := Or.inr ⟨base76_20,init76_20⟩
def base76_21 : Nat := baseWord 76 21
theorem init76_21 : initialOK (boxAt 76 21) (cachedGrid 76 21) base76_21 = true ∧
    basicTree 76 21 base76_21 = true := by
  have h : (initialOK (boxAt 76 21) (cachedGrid 76 21) base76_21 &&
      basicTree 76 21 base76_21) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_21 : Prepared 76 21 := Or.inr ⟨base76_21,init76_21⟩
def base76_22 : Nat := baseWord 76 22
theorem init76_22 : initialOK (boxAt 76 22) (cachedGrid 76 22) base76_22 = true ∧
    basicTree 76 22 base76_22 = true := by
  have h : (initialOK (boxAt 76 22) (cachedGrid 76 22) base76_22 &&
      basicTree 76 22 base76_22) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_22 : Prepared 76 22 := Or.inr ⟨base76_22,init76_22⟩
def base76_23 : Nat := baseWord 76 23
theorem init76_23 : initialOK (boxAt 76 23) (cachedGrid 76 23) base76_23 = true ∧
    basicTree 76 23 base76_23 = true := by
  have h : (initialOK (boxAt 76 23) (cachedGrid 76 23) base76_23 &&
      basicTree 76 23 base76_23) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_23 : Prepared 76 23 := Or.inr ⟨base76_23,init76_23⟩
def base76_24 : Nat := baseWord 76 24
theorem init76_24 : initialOK (boxAt 76 24) (cachedGrid 76 24) base76_24 = true ∧
    basicTree 76 24 base76_24 = true := by
  have h : (initialOK (boxAt 76 24) (cachedGrid 76 24) base76_24 &&
      basicTree 76 24 base76_24) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_24 : Prepared 76 24 := Or.inr ⟨base76_24,init76_24⟩
def base76_25 : Nat := baseWord 76 25
theorem init76_25 : initialOK (boxAt 76 25) (cachedGrid 76 25) base76_25 = true ∧
    basicTree 76 25 base76_25 = true := by
  have h : (initialOK (boxAt 76 25) (cachedGrid 76 25) base76_25 &&
      basicTree 76 25 base76_25) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_25 : Prepared 76 25 := Or.inr ⟨base76_25,init76_25⟩
def base76_26 : Nat := baseWord 76 26
theorem init76_26 : initialOK (boxAt 76 26) (cachedGrid 76 26) base76_26 = true ∧
    basicTree 76 26 base76_26 = true := by
  have h : (initialOK (boxAt 76 26) (cachedGrid 76 26) base76_26 &&
      basicTree 76 26 base76_26) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_26 : Prepared 76 26 := Or.inr ⟨base76_26,init76_26⟩
def base76_27 : Nat := baseWord 76 27
theorem init76_27 : initialOK (boxAt 76 27) (cachedGrid 76 27) base76_27 = true ∧
    basicTree 76 27 base76_27 = true := by
  have h : (initialOK (boxAt 76 27) (cachedGrid 76 27) base76_27 &&
      basicTree 76 27 base76_27) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_27 : Prepared 76 27 := Or.inr ⟨base76_27,init76_27⟩
def base76_28 : Nat := baseWord 76 28
theorem init76_28 : initialOK (boxAt 76 28) (cachedGrid 76 28) base76_28 = true ∧
    basicTree 76 28 base76_28 = true := by
  have h : (initialOK (boxAt 76 28) (cachedGrid 76 28) base76_28 &&
      basicTree 76 28 base76_28) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_28 : Prepared 76 28 := Or.inr ⟨base76_28,init76_28⟩
def base76_29 : Nat := baseWord 76 29
theorem init76_29 : initialOK (boxAt 76 29) (cachedGrid 76 29) base76_29 = true ∧
    basicTree 76 29 base76_29 = true := by
  have h : (initialOK (boxAt 76 29) (cachedGrid 76 29) base76_29 &&
      basicTree 76 29 base76_29) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_29 : Prepared 76 29 := Or.inr ⟨base76_29,init76_29⟩
def base76_30 : Nat := baseWord 76 30
theorem init76_30 : initialOK (boxAt 76 30) (cachedGrid 76 30) base76_30 = true ∧
    basicTree 76 30 base76_30 = true := by
  have h : (initialOK (boxAt 76 30) (cachedGrid 76 30) base76_30 &&
      basicTree 76 30 base76_30) = true := by
    rw [basicTree, treeAt_row 76 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep76_30 : Prepared 76 30 := Or.inr ⟨base76_30,init76_30⟩
theorem prep76_31 : Prepared 76 31 := Or.inl (by decide +kernel)

end Stage8Universal.D512
