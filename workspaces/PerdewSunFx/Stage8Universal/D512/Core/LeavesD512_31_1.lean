import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base31_16 : Nat := baseWord 31 16
theorem init31_16 : initialOK (boxAt 31 16) (cachedGrid 31 16) base31_16 = true ∧
    basicTree 31 16 base31_16 = true := by
  have h : (initialOK (boxAt 31 16) (cachedGrid 31 16) base31_16 &&
      basicTree 31 16 base31_16) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_16 : Prepared 31 16 := Or.inr ⟨base31_16,init31_16⟩
def base31_17 : Nat := baseWord 31 17
theorem init31_17 : initialOK (boxAt 31 17) (cachedGrid 31 17) base31_17 = true ∧
    basicTree 31 17 base31_17 = true := by
  have h : (initialOK (boxAt 31 17) (cachedGrid 31 17) base31_17 &&
      basicTree 31 17 base31_17) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_17 : Prepared 31 17 := Or.inr ⟨base31_17,init31_17⟩
def base31_18 : Nat := baseWord 31 18
theorem init31_18 : initialOK (boxAt 31 18) (cachedGrid 31 18) base31_18 = true ∧
    basicTree 31 18 base31_18 = true := by
  have h : (initialOK (boxAt 31 18) (cachedGrid 31 18) base31_18 &&
      basicTree 31 18 base31_18) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_18 : Prepared 31 18 := Or.inr ⟨base31_18,init31_18⟩
def base31_19 : Nat := baseWord 31 19
theorem init31_19 : initialOK (boxAt 31 19) (cachedGrid 31 19) base31_19 = true ∧
    basicTree 31 19 base31_19 = true := by
  have h : (initialOK (boxAt 31 19) (cachedGrid 31 19) base31_19 &&
      basicTree 31 19 base31_19) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_19 : Prepared 31 19 := Or.inr ⟨base31_19,init31_19⟩
def base31_20 : Nat := baseWord 31 20
theorem init31_20 : initialOK (boxAt 31 20) (cachedGrid 31 20) base31_20 = true ∧
    basicTree 31 20 base31_20 = true := by
  have h : (initialOK (boxAt 31 20) (cachedGrid 31 20) base31_20 &&
      basicTree 31 20 base31_20) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_20 : Prepared 31 20 := Or.inr ⟨base31_20,init31_20⟩
def base31_21 : Nat := baseWord 31 21
theorem init31_21 : initialOK (boxAt 31 21) (cachedGrid 31 21) base31_21 = true ∧
    basicTree 31 21 base31_21 = true := by
  have h : (initialOK (boxAt 31 21) (cachedGrid 31 21) base31_21 &&
      basicTree 31 21 base31_21) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_21 : Prepared 31 21 := Or.inr ⟨base31_21,init31_21⟩
def base31_22 : Nat := baseWord 31 22
theorem init31_22 : initialOK (boxAt 31 22) (cachedGrid 31 22) base31_22 = true ∧
    basicTree 31 22 base31_22 = true := by
  have h : (initialOK (boxAt 31 22) (cachedGrid 31 22) base31_22 &&
      basicTree 31 22 base31_22) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_22 : Prepared 31 22 := Or.inr ⟨base31_22,init31_22⟩
def base31_23 : Nat := baseWord 31 23
theorem init31_23 : initialOK (boxAt 31 23) (cachedGrid 31 23) base31_23 = true ∧
    basicTree 31 23 base31_23 = true := by
  have h : (initialOK (boxAt 31 23) (cachedGrid 31 23) base31_23 &&
      basicTree 31 23 base31_23) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_23 : Prepared 31 23 := Or.inr ⟨base31_23,init31_23⟩
def base31_24 : Nat := baseWord 31 24
theorem init31_24 : initialOK (boxAt 31 24) (cachedGrid 31 24) base31_24 = true ∧
    basicTree 31 24 base31_24 = true := by
  have h : (initialOK (boxAt 31 24) (cachedGrid 31 24) base31_24 &&
      basicTree 31 24 base31_24) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_24 : Prepared 31 24 := Or.inr ⟨base31_24,init31_24⟩
def base31_25 : Nat := baseWord 31 25
theorem init31_25 : initialOK (boxAt 31 25) (cachedGrid 31 25) base31_25 = true ∧
    basicTree 31 25 base31_25 = true := by
  have h : (initialOK (boxAt 31 25) (cachedGrid 31 25) base31_25 &&
      basicTree 31 25 base31_25) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_25 : Prepared 31 25 := Or.inr ⟨base31_25,init31_25⟩
def base31_26 : Nat := baseWord 31 26
theorem init31_26 : initialOK (boxAt 31 26) (cachedGrid 31 26) base31_26 = true ∧
    basicTree 31 26 base31_26 = true := by
  have h : (initialOK (boxAt 31 26) (cachedGrid 31 26) base31_26 &&
      basicTree 31 26 base31_26) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_26 : Prepared 31 26 := Or.inr ⟨base31_26,init31_26⟩
def base31_27 : Nat := baseWord 31 27
theorem init31_27 : initialOK (boxAt 31 27) (cachedGrid 31 27) base31_27 = true ∧
    basicTree 31 27 base31_27 = true := by
  have h : (initialOK (boxAt 31 27) (cachedGrid 31 27) base31_27 &&
      basicTree 31 27 base31_27) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_27 : Prepared 31 27 := Or.inr ⟨base31_27,init31_27⟩
def base31_28 : Nat := baseWord 31 28
theorem init31_28 : initialOK (boxAt 31 28) (cachedGrid 31 28) base31_28 = true ∧
    basicTree 31 28 base31_28 = true := by
  have h : (initialOK (boxAt 31 28) (cachedGrid 31 28) base31_28 &&
      basicTree 31 28 base31_28) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_28 : Prepared 31 28 := Or.inr ⟨base31_28,init31_28⟩
def base31_29 : Nat := baseWord 31 29
theorem init31_29 : initialOK (boxAt 31 29) (cachedGrid 31 29) base31_29 = true ∧
    basicTree 31 29 base31_29 = true := by
  have h : (initialOK (boxAt 31 29) (cachedGrid 31 29) base31_29 &&
      basicTree 31 29 base31_29) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_29 : Prepared 31 29 := Or.inr ⟨base31_29,init31_29⟩
def base31_30 : Nat := baseWord 31 30
theorem init31_30 : initialOK (boxAt 31 30) (cachedGrid 31 30) base31_30 = true ∧
    basicTree 31 30 base31_30 = true := by
  have h : (initialOK (boxAt 31 30) (cachedGrid 31 30) base31_30 &&
      basicTree 31 30 base31_30) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_30 : Prepared 31 30 := Or.inr ⟨base31_30,init31_30⟩
def base31_31 : Nat := baseWord 31 31
theorem init31_31 : initialOK (boxAt 31 31) (cachedGrid 31 31) base31_31 = true ∧
    basicTree 31 31 base31_31 = true := by
  have h : (initialOK (boxAt 31 31) (cachedGrid 31 31) base31_31 &&
      basicTree 31 31 base31_31) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_31 : Prepared 31 31 := Or.inr ⟨base31_31,init31_31⟩

end Stage8Universal.D512
