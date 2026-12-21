import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base27_16 : Nat := baseWord 27 16
theorem init27_16 : initialOK (boxAt 27 16) (cachedGrid 27 16) base27_16 = true ∧
    basicTree 27 16 base27_16 = true := by
  have h : (initialOK (boxAt 27 16) (cachedGrid 27 16) base27_16 &&
      basicTree 27 16 base27_16) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_16 : Prepared 27 16 := Or.inr ⟨base27_16,init27_16⟩
def base27_17 : Nat := baseWord 27 17
theorem init27_17 : initialOK (boxAt 27 17) (cachedGrid 27 17) base27_17 = true ∧
    basicTree 27 17 base27_17 = true := by
  have h : (initialOK (boxAt 27 17) (cachedGrid 27 17) base27_17 &&
      basicTree 27 17 base27_17) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_17 : Prepared 27 17 := Or.inr ⟨base27_17,init27_17⟩
def base27_18 : Nat := baseWord 27 18
theorem init27_18 : initialOK (boxAt 27 18) (cachedGrid 27 18) base27_18 = true ∧
    basicTree 27 18 base27_18 = true := by
  have h : (initialOK (boxAt 27 18) (cachedGrid 27 18) base27_18 &&
      basicTree 27 18 base27_18) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_18 : Prepared 27 18 := Or.inr ⟨base27_18,init27_18⟩
def base27_19 : Nat := baseWord 27 19
theorem init27_19 : initialOK (boxAt 27 19) (cachedGrid 27 19) base27_19 = true ∧
    basicTree 27 19 base27_19 = true := by
  have h : (initialOK (boxAt 27 19) (cachedGrid 27 19) base27_19 &&
      basicTree 27 19 base27_19) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_19 : Prepared 27 19 := Or.inr ⟨base27_19,init27_19⟩
def base27_20 : Nat := baseWord 27 20
theorem init27_20 : initialOK (boxAt 27 20) (cachedGrid 27 20) base27_20 = true ∧
    basicTree 27 20 base27_20 = true := by
  have h : (initialOK (boxAt 27 20) (cachedGrid 27 20) base27_20 &&
      basicTree 27 20 base27_20) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_20 : Prepared 27 20 := Or.inr ⟨base27_20,init27_20⟩
def base27_21 : Nat := baseWord 27 21
theorem init27_21 : initialOK (boxAt 27 21) (cachedGrid 27 21) base27_21 = true ∧
    basicTree 27 21 base27_21 = true := by
  have h : (initialOK (boxAt 27 21) (cachedGrid 27 21) base27_21 &&
      basicTree 27 21 base27_21) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_21 : Prepared 27 21 := Or.inr ⟨base27_21,init27_21⟩
def base27_22 : Nat := baseWord 27 22
theorem init27_22 : initialOK (boxAt 27 22) (cachedGrid 27 22) base27_22 = true ∧
    basicTree 27 22 base27_22 = true := by
  have h : (initialOK (boxAt 27 22) (cachedGrid 27 22) base27_22 &&
      basicTree 27 22 base27_22) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_22 : Prepared 27 22 := Or.inr ⟨base27_22,init27_22⟩
def base27_23 : Nat := baseWord 27 23
theorem init27_23 : initialOK (boxAt 27 23) (cachedGrid 27 23) base27_23 = true ∧
    basicTree 27 23 base27_23 = true := by
  have h : (initialOK (boxAt 27 23) (cachedGrid 27 23) base27_23 &&
      basicTree 27 23 base27_23) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_23 : Prepared 27 23 := Or.inr ⟨base27_23,init27_23⟩
def base27_24 : Nat := baseWord 27 24
theorem init27_24 : initialOK (boxAt 27 24) (cachedGrid 27 24) base27_24 = true ∧
    basicTree 27 24 base27_24 = true := by
  have h : (initialOK (boxAt 27 24) (cachedGrid 27 24) base27_24 &&
      basicTree 27 24 base27_24) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_24 : Prepared 27 24 := Or.inr ⟨base27_24,init27_24⟩
def base27_25 : Nat := baseWord 27 25
theorem init27_25 : initialOK (boxAt 27 25) (cachedGrid 27 25) base27_25 = true ∧
    basicTree 27 25 base27_25 = true := by
  have h : (initialOK (boxAt 27 25) (cachedGrid 27 25) base27_25 &&
      basicTree 27 25 base27_25) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_25 : Prepared 27 25 := Or.inr ⟨base27_25,init27_25⟩
def base27_26 : Nat := baseWord 27 26
theorem init27_26 : initialOK (boxAt 27 26) (cachedGrid 27 26) base27_26 = true ∧
    basicTree 27 26 base27_26 = true := by
  have h : (initialOK (boxAt 27 26) (cachedGrid 27 26) base27_26 &&
      basicTree 27 26 base27_26) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_26 : Prepared 27 26 := Or.inr ⟨base27_26,init27_26⟩
def base27_27 : Nat := baseWord 27 27
theorem init27_27 : initialOK (boxAt 27 27) (cachedGrid 27 27) base27_27 = true ∧
    basicTree 27 27 base27_27 = true := by
  have h : (initialOK (boxAt 27 27) (cachedGrid 27 27) base27_27 &&
      basicTree 27 27 base27_27) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_27 : Prepared 27 27 := Or.inr ⟨base27_27,init27_27⟩
def base27_28 : Nat := baseWord 27 28
theorem init27_28 : initialOK (boxAt 27 28) (cachedGrid 27 28) base27_28 = true ∧
    basicTree 27 28 base27_28 = true := by
  have h : (initialOK (boxAt 27 28) (cachedGrid 27 28) base27_28 &&
      basicTree 27 28 base27_28) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_28 : Prepared 27 28 := Or.inr ⟨base27_28,init27_28⟩
def base27_29 : Nat := baseWord 27 29
theorem init27_29 : initialOK (boxAt 27 29) (cachedGrid 27 29) base27_29 = true ∧
    basicTree 27 29 base27_29 = true := by
  have h : (initialOK (boxAt 27 29) (cachedGrid 27 29) base27_29 &&
      basicTree 27 29 base27_29) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_29 : Prepared 27 29 := Or.inr ⟨base27_29,init27_29⟩
def base27_30 : Nat := baseWord 27 30
theorem init27_30 : initialOK (boxAt 27 30) (cachedGrid 27 30) base27_30 = true ∧
    basicTree 27 30 base27_30 = true := by
  have h : (initialOK (boxAt 27 30) (cachedGrid 27 30) base27_30 &&
      basicTree 27 30 base27_30) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_30 : Prepared 27 30 := Or.inr ⟨base27_30,init27_30⟩
def base27_31 : Nat := baseWord 27 31
theorem init27_31 : initialOK (boxAt 27 31) (cachedGrid 27 31) base27_31 = true ∧
    basicTree 27 31 base27_31 = true := by
  have h : (initialOK (boxAt 27 31) (cachedGrid 27 31) base27_31 &&
      basicTree 27 31 base27_31) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_31 : Prepared 27 31 := Or.inr ⟨base27_31,init27_31⟩

end Stage8Universal.D512
