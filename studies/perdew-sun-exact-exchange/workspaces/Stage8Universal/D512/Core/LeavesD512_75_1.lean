import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base75_16 : Nat := baseWord 75 16
theorem init75_16 : initialOK (boxAt 75 16) (cachedGrid 75 16) base75_16 = true ∧
    basicTree 75 16 base75_16 = true := by
  have h : (initialOK (boxAt 75 16) (cachedGrid 75 16) base75_16 &&
      basicTree 75 16 base75_16) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_16 : Prepared 75 16 := Or.inr ⟨base75_16,init75_16⟩
def base75_17 : Nat := baseWord 75 17
theorem init75_17 : initialOK (boxAt 75 17) (cachedGrid 75 17) base75_17 = true ∧
    basicTree 75 17 base75_17 = true := by
  have h : (initialOK (boxAt 75 17) (cachedGrid 75 17) base75_17 &&
      basicTree 75 17 base75_17) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_17 : Prepared 75 17 := Or.inr ⟨base75_17,init75_17⟩
def base75_18 : Nat := baseWord 75 18
theorem init75_18 : initialOK (boxAt 75 18) (cachedGrid 75 18) base75_18 = true ∧
    basicTree 75 18 base75_18 = true := by
  have h : (initialOK (boxAt 75 18) (cachedGrid 75 18) base75_18 &&
      basicTree 75 18 base75_18) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_18 : Prepared 75 18 := Or.inr ⟨base75_18,init75_18⟩
def base75_19 : Nat := baseWord 75 19
theorem init75_19 : initialOK (boxAt 75 19) (cachedGrid 75 19) base75_19 = true ∧
    basicTree 75 19 base75_19 = true := by
  have h : (initialOK (boxAt 75 19) (cachedGrid 75 19) base75_19 &&
      basicTree 75 19 base75_19) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_19 : Prepared 75 19 := Or.inr ⟨base75_19,init75_19⟩
def base75_20 : Nat := baseWord 75 20
theorem init75_20 : initialOK (boxAt 75 20) (cachedGrid 75 20) base75_20 = true ∧
    basicTree 75 20 base75_20 = true := by
  have h : (initialOK (boxAt 75 20) (cachedGrid 75 20) base75_20 &&
      basicTree 75 20 base75_20) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_20 : Prepared 75 20 := Or.inr ⟨base75_20,init75_20⟩
def base75_21 : Nat := baseWord 75 21
theorem init75_21 : initialOK (boxAt 75 21) (cachedGrid 75 21) base75_21 = true ∧
    basicTree 75 21 base75_21 = true := by
  have h : (initialOK (boxAt 75 21) (cachedGrid 75 21) base75_21 &&
      basicTree 75 21 base75_21) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_21 : Prepared 75 21 := Or.inr ⟨base75_21,init75_21⟩
def base75_22 : Nat := baseWord 75 22
theorem init75_22 : initialOK (boxAt 75 22) (cachedGrid 75 22) base75_22 = true ∧
    basicTree 75 22 base75_22 = true := by
  have h : (initialOK (boxAt 75 22) (cachedGrid 75 22) base75_22 &&
      basicTree 75 22 base75_22) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_22 : Prepared 75 22 := Or.inr ⟨base75_22,init75_22⟩
def base75_23 : Nat := baseWord 75 23
theorem init75_23 : initialOK (boxAt 75 23) (cachedGrid 75 23) base75_23 = true ∧
    basicTree 75 23 base75_23 = true := by
  have h : (initialOK (boxAt 75 23) (cachedGrid 75 23) base75_23 &&
      basicTree 75 23 base75_23) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_23 : Prepared 75 23 := Or.inr ⟨base75_23,init75_23⟩
def base75_24 : Nat := baseWord 75 24
theorem init75_24 : initialOK (boxAt 75 24) (cachedGrid 75 24) base75_24 = true ∧
    basicTree 75 24 base75_24 = true := by
  have h : (initialOK (boxAt 75 24) (cachedGrid 75 24) base75_24 &&
      basicTree 75 24 base75_24) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_24 : Prepared 75 24 := Or.inr ⟨base75_24,init75_24⟩
def base75_25 : Nat := baseWord 75 25
theorem init75_25 : initialOK (boxAt 75 25) (cachedGrid 75 25) base75_25 = true ∧
    basicTree 75 25 base75_25 = true := by
  have h : (initialOK (boxAt 75 25) (cachedGrid 75 25) base75_25 &&
      basicTree 75 25 base75_25) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_25 : Prepared 75 25 := Or.inr ⟨base75_25,init75_25⟩
def base75_26 : Nat := baseWord 75 26
theorem init75_26 : initialOK (boxAt 75 26) (cachedGrid 75 26) base75_26 = true ∧
    basicTree 75 26 base75_26 = true := by
  have h : (initialOK (boxAt 75 26) (cachedGrid 75 26) base75_26 &&
      basicTree 75 26 base75_26) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_26 : Prepared 75 26 := Or.inr ⟨base75_26,init75_26⟩
def base75_27 : Nat := baseWord 75 27
theorem init75_27 : initialOK (boxAt 75 27) (cachedGrid 75 27) base75_27 = true ∧
    basicTree 75 27 base75_27 = true := by
  have h : (initialOK (boxAt 75 27) (cachedGrid 75 27) base75_27 &&
      basicTree 75 27 base75_27) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_27 : Prepared 75 27 := Or.inr ⟨base75_27,init75_27⟩
def base75_28 : Nat := baseWord 75 28
theorem init75_28 : initialOK (boxAt 75 28) (cachedGrid 75 28) base75_28 = true ∧
    basicTree 75 28 base75_28 = true := by
  have h : (initialOK (boxAt 75 28) (cachedGrid 75 28) base75_28 &&
      basicTree 75 28 base75_28) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_28 : Prepared 75 28 := Or.inr ⟨base75_28,init75_28⟩
def base75_29 : Nat := baseWord 75 29
theorem init75_29 : initialOK (boxAt 75 29) (cachedGrid 75 29) base75_29 = true ∧
    basicTree 75 29 base75_29 = true := by
  have h : (initialOK (boxAt 75 29) (cachedGrid 75 29) base75_29 &&
      basicTree 75 29 base75_29) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_29 : Prepared 75 29 := Or.inr ⟨base75_29,init75_29⟩
def base75_30 : Nat := baseWord 75 30
theorem init75_30 : initialOK (boxAt 75 30) (cachedGrid 75 30) base75_30 = true ∧
    basicTree 75 30 base75_30 = true := by
  have h : (initialOK (boxAt 75 30) (cachedGrid 75 30) base75_30 &&
      basicTree 75 30 base75_30) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_30 : Prepared 75 30 := Or.inr ⟨base75_30,init75_30⟩
def base75_31 : Nat := baseWord 75 31
theorem init75_31 : initialOK (boxAt 75 31) (cachedGrid 75 31) base75_31 = true ∧
    basicTree 75 31 base75_31 = true := by
  have h : (initialOK (boxAt 75 31) (cachedGrid 75 31) base75_31 &&
      basicTree 75 31 base75_31) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_31 : Prepared 75 31 := Or.inr ⟨base75_31,init75_31⟩

end Stage8Universal.D512
