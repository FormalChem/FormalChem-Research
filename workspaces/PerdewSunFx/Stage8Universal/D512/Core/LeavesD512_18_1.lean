import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base18_16 : Nat := baseWord 18 16
theorem init18_16 : initialOK (boxAt 18 16) (cachedGrid 18 16) base18_16 = true ∧
    basicTree 18 16 base18_16 = true := by
  have h : (initialOK (boxAt 18 16) (cachedGrid 18 16) base18_16 &&
      basicTree 18 16 base18_16) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_16 : Prepared 18 16 := Or.inr ⟨base18_16,init18_16⟩
def base18_17 : Nat := baseWord 18 17
theorem init18_17 : initialOK (boxAt 18 17) (cachedGrid 18 17) base18_17 = true ∧
    basicTree 18 17 base18_17 = true := by
  have h : (initialOK (boxAt 18 17) (cachedGrid 18 17) base18_17 &&
      basicTree 18 17 base18_17) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_17 : Prepared 18 17 := Or.inr ⟨base18_17,init18_17⟩
def base18_18 : Nat := baseWord 18 18
theorem init18_18 : initialOK (boxAt 18 18) (cachedGrid 18 18) base18_18 = true ∧
    basicTree 18 18 base18_18 = true := by
  have h : (initialOK (boxAt 18 18) (cachedGrid 18 18) base18_18 &&
      basicTree 18 18 base18_18) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_18 : Prepared 18 18 := Or.inr ⟨base18_18,init18_18⟩
def base18_19 : Nat := baseWord 18 19
theorem init18_19 : initialOK (boxAt 18 19) (cachedGrid 18 19) base18_19 = true ∧
    basicTree 18 19 base18_19 = true := by
  have h : (initialOK (boxAt 18 19) (cachedGrid 18 19) base18_19 &&
      basicTree 18 19 base18_19) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_19 : Prepared 18 19 := Or.inr ⟨base18_19,init18_19⟩
def base18_20 : Nat := baseWord 18 20
theorem init18_20 : initialOK (boxAt 18 20) (cachedGrid 18 20) base18_20 = true ∧
    basicTree 18 20 base18_20 = true := by
  have h : (initialOK (boxAt 18 20) (cachedGrid 18 20) base18_20 &&
      basicTree 18 20 base18_20) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_20 : Prepared 18 20 := Or.inr ⟨base18_20,init18_20⟩
def base18_21 : Nat := baseWord 18 21
theorem init18_21 : initialOK (boxAt 18 21) (cachedGrid 18 21) base18_21 = true ∧
    basicTree 18 21 base18_21 = true := by
  have h : (initialOK (boxAt 18 21) (cachedGrid 18 21) base18_21 &&
      basicTree 18 21 base18_21) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_21 : Prepared 18 21 := Or.inr ⟨base18_21,init18_21⟩
def base18_22 : Nat := baseWord 18 22
theorem init18_22 : initialOK (boxAt 18 22) (cachedGrid 18 22) base18_22 = true ∧
    basicTree 18 22 base18_22 = true := by
  have h : (initialOK (boxAt 18 22) (cachedGrid 18 22) base18_22 &&
      basicTree 18 22 base18_22) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_22 : Prepared 18 22 := Or.inr ⟨base18_22,init18_22⟩
def base18_23 : Nat := baseWord 18 23
theorem init18_23 : initialOK (boxAt 18 23) (cachedGrid 18 23) base18_23 = true ∧
    basicTree 18 23 base18_23 = true := by
  have h : (initialOK (boxAt 18 23) (cachedGrid 18 23) base18_23 &&
      basicTree 18 23 base18_23) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_23 : Prepared 18 23 := Or.inr ⟨base18_23,init18_23⟩
def base18_24 : Nat := baseWord 18 24
theorem init18_24 : initialOK (boxAt 18 24) (cachedGrid 18 24) base18_24 = true ∧
    basicTree 18 24 base18_24 = true := by
  have h : (initialOK (boxAt 18 24) (cachedGrid 18 24) base18_24 &&
      basicTree 18 24 base18_24) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_24 : Prepared 18 24 := Or.inr ⟨base18_24,init18_24⟩
def base18_25 : Nat := baseWord 18 25
theorem init18_25 : initialOK (boxAt 18 25) (cachedGrid 18 25) base18_25 = true ∧
    basicTree 18 25 base18_25 = true := by
  have h : (initialOK (boxAt 18 25) (cachedGrid 18 25) base18_25 &&
      basicTree 18 25 base18_25) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_25 : Prepared 18 25 := Or.inr ⟨base18_25,init18_25⟩
def base18_26 : Nat := baseWord 18 26
theorem init18_26 : initialOK (boxAt 18 26) (cachedGrid 18 26) base18_26 = true ∧
    basicTree 18 26 base18_26 = true := by
  have h : (initialOK (boxAt 18 26) (cachedGrid 18 26) base18_26 &&
      basicTree 18 26 base18_26) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_26 : Prepared 18 26 := Or.inr ⟨base18_26,init18_26⟩
def base18_27 : Nat := baseWord 18 27
theorem init18_27 : initialOK (boxAt 18 27) (cachedGrid 18 27) base18_27 = true ∧
    basicTree 18 27 base18_27 = true := by
  have h : (initialOK (boxAt 18 27) (cachedGrid 18 27) base18_27 &&
      basicTree 18 27 base18_27) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_27 : Prepared 18 27 := Or.inr ⟨base18_27,init18_27⟩
def base18_28 : Nat := baseWord 18 28
theorem init18_28 : initialOK (boxAt 18 28) (cachedGrid 18 28) base18_28 = true ∧
    basicTree 18 28 base18_28 = true := by
  have h : (initialOK (boxAt 18 28) (cachedGrid 18 28) base18_28 &&
      basicTree 18 28 base18_28) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_28 : Prepared 18 28 := Or.inr ⟨base18_28,init18_28⟩
def base18_29 : Nat := baseWord 18 29
theorem init18_29 : initialOK (boxAt 18 29) (cachedGrid 18 29) base18_29 = true ∧
    basicTree 18 29 base18_29 = true := by
  have h : (initialOK (boxAt 18 29) (cachedGrid 18 29) base18_29 &&
      basicTree 18 29 base18_29) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_29 : Prepared 18 29 := Or.inr ⟨base18_29,init18_29⟩
def base18_30 : Nat := baseWord 18 30
theorem init18_30 : initialOK (boxAt 18 30) (cachedGrid 18 30) base18_30 = true ∧
    basicTree 18 30 base18_30 = true := by
  have h : (initialOK (boxAt 18 30) (cachedGrid 18 30) base18_30 &&
      basicTree 18 30 base18_30) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_30 : Prepared 18 30 := Or.inr ⟨base18_30,init18_30⟩
def base18_31 : Nat := baseWord 18 31
theorem init18_31 : initialOK (boxAt 18 31) (cachedGrid 18 31) base18_31 = true ∧
    basicTree 18 31 base18_31 = true := by
  have h : (initialOK (boxAt 18 31) (cachedGrid 18 31) base18_31 &&
      basicTree 18 31 base18_31) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_31 : Prepared 18 31 := Or.inr ⟨base18_31,init18_31⟩

end Stage8Universal.D512
