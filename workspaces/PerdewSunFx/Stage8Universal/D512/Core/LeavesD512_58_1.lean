import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base58_16 : Nat := baseWord 58 16
theorem init58_16 : initialOK (boxAt 58 16) (cachedGrid 58 16) base58_16 = true ∧
    basicTree 58 16 base58_16 = true := by
  have h : (initialOK (boxAt 58 16) (cachedGrid 58 16) base58_16 &&
      basicTree 58 16 base58_16) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_16 : Prepared 58 16 := Or.inr ⟨base58_16,init58_16⟩
def base58_17 : Nat := baseWord 58 17
theorem init58_17 : initialOK (boxAt 58 17) (cachedGrid 58 17) base58_17 = true ∧
    basicTree 58 17 base58_17 = true := by
  have h : (initialOK (boxAt 58 17) (cachedGrid 58 17) base58_17 &&
      basicTree 58 17 base58_17) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_17 : Prepared 58 17 := Or.inr ⟨base58_17,init58_17⟩
def base58_18 : Nat := baseWord 58 18
theorem init58_18 : initialOK (boxAt 58 18) (cachedGrid 58 18) base58_18 = true ∧
    basicTree 58 18 base58_18 = true := by
  have h : (initialOK (boxAt 58 18) (cachedGrid 58 18) base58_18 &&
      basicTree 58 18 base58_18) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_18 : Prepared 58 18 := Or.inr ⟨base58_18,init58_18⟩
def base58_19 : Nat := baseWord 58 19
theorem init58_19 : initialOK (boxAt 58 19) (cachedGrid 58 19) base58_19 = true ∧
    basicTree 58 19 base58_19 = true := by
  have h : (initialOK (boxAt 58 19) (cachedGrid 58 19) base58_19 &&
      basicTree 58 19 base58_19) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_19 : Prepared 58 19 := Or.inr ⟨base58_19,init58_19⟩
def base58_20 : Nat := baseWord 58 20
theorem init58_20 : initialOK (boxAt 58 20) (cachedGrid 58 20) base58_20 = true ∧
    basicTree 58 20 base58_20 = true := by
  have h : (initialOK (boxAt 58 20) (cachedGrid 58 20) base58_20 &&
      basicTree 58 20 base58_20) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_20 : Prepared 58 20 := Or.inr ⟨base58_20,init58_20⟩
def base58_21 : Nat := baseWord 58 21
theorem init58_21 : initialOK (boxAt 58 21) (cachedGrid 58 21) base58_21 = true ∧
    basicTree 58 21 base58_21 = true := by
  have h : (initialOK (boxAt 58 21) (cachedGrid 58 21) base58_21 &&
      basicTree 58 21 base58_21) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_21 : Prepared 58 21 := Or.inr ⟨base58_21,init58_21⟩
def base58_22 : Nat := baseWord 58 22
theorem init58_22 : initialOK (boxAt 58 22) (cachedGrid 58 22) base58_22 = true ∧
    basicTree 58 22 base58_22 = true := by
  have h : (initialOK (boxAt 58 22) (cachedGrid 58 22) base58_22 &&
      basicTree 58 22 base58_22) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_22 : Prepared 58 22 := Or.inr ⟨base58_22,init58_22⟩
def base58_23 : Nat := baseWord 58 23
theorem init58_23 : initialOK (boxAt 58 23) (cachedGrid 58 23) base58_23 = true ∧
    basicTree 58 23 base58_23 = true := by
  have h : (initialOK (boxAt 58 23) (cachedGrid 58 23) base58_23 &&
      basicTree 58 23 base58_23) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_23 : Prepared 58 23 := Or.inr ⟨base58_23,init58_23⟩
def base58_24 : Nat := baseWord 58 24
theorem init58_24 : initialOK (boxAt 58 24) (cachedGrid 58 24) base58_24 = true ∧
    basicTree 58 24 base58_24 = true := by
  have h : (initialOK (boxAt 58 24) (cachedGrid 58 24) base58_24 &&
      basicTree 58 24 base58_24) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_24 : Prepared 58 24 := Or.inr ⟨base58_24,init58_24⟩
def base58_25 : Nat := baseWord 58 25
theorem init58_25 : initialOK (boxAt 58 25) (cachedGrid 58 25) base58_25 = true ∧
    basicTree 58 25 base58_25 = true := by
  have h : (initialOK (boxAt 58 25) (cachedGrid 58 25) base58_25 &&
      basicTree 58 25 base58_25) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_25 : Prepared 58 25 := Or.inr ⟨base58_25,init58_25⟩
def base58_26 : Nat := baseWord 58 26
theorem init58_26 : initialOK (boxAt 58 26) (cachedGrid 58 26) base58_26 = true ∧
    basicTree 58 26 base58_26 = true := by
  have h : (initialOK (boxAt 58 26) (cachedGrid 58 26) base58_26 &&
      basicTree 58 26 base58_26) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_26 : Prepared 58 26 := Or.inr ⟨base58_26,init58_26⟩
def base58_27 : Nat := baseWord 58 27
theorem init58_27 : initialOK (boxAt 58 27) (cachedGrid 58 27) base58_27 = true ∧
    basicTree 58 27 base58_27 = true := by
  have h : (initialOK (boxAt 58 27) (cachedGrid 58 27) base58_27 &&
      basicTree 58 27 base58_27) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_27 : Prepared 58 27 := Or.inr ⟨base58_27,init58_27⟩
def base58_28 : Nat := baseWord 58 28
theorem init58_28 : initialOK (boxAt 58 28) (cachedGrid 58 28) base58_28 = true ∧
    basicTree 58 28 base58_28 = true := by
  have h : (initialOK (boxAt 58 28) (cachedGrid 58 28) base58_28 &&
      basicTree 58 28 base58_28) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_28 : Prepared 58 28 := Or.inr ⟨base58_28,init58_28⟩
def base58_29 : Nat := baseWord 58 29
theorem init58_29 : initialOK (boxAt 58 29) (cachedGrid 58 29) base58_29 = true ∧
    basicTree 58 29 base58_29 = true := by
  have h : (initialOK (boxAt 58 29) (cachedGrid 58 29) base58_29 &&
      basicTree 58 29 base58_29) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_29 : Prepared 58 29 := Or.inr ⟨base58_29,init58_29⟩
def base58_30 : Nat := baseWord 58 30
theorem init58_30 : initialOK (boxAt 58 30) (cachedGrid 58 30) base58_30 = true ∧
    basicTree 58 30 base58_30 = true := by
  have h : (initialOK (boxAt 58 30) (cachedGrid 58 30) base58_30 &&
      basicTree 58 30 base58_30) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_30 : Prepared 58 30 := Or.inr ⟨base58_30,init58_30⟩
def base58_31 : Nat := baseWord 58 31
theorem init58_31 : initialOK (boxAt 58 31) (cachedGrid 58 31) base58_31 = true ∧
    basicTree 58 31 base58_31 = true := by
  have h : (initialOK (boxAt 58 31) (cachedGrid 58 31) base58_31 &&
      basicTree 58 31 base58_31) = true := by
    rw [basicTree, treeAt_row 58 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep58_31 : Prepared 58 31 := Or.inr ⟨base58_31,init58_31⟩

end Stage8Universal.D512
