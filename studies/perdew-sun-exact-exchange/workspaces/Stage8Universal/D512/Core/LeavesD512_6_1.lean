import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_16 : Nat := baseWord 6 16
theorem init6_16 : initialOK (boxAt 6 16) (cachedGrid 6 16) base6_16 = true ∧
    basicTree 6 16 base6_16 = true := by
  have h : (initialOK (boxAt 6 16) (cachedGrid 6 16) base6_16 &&
      basicTree 6 16 base6_16) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_16 : Prepared 6 16 := Or.inr ⟨base6_16,init6_16⟩
def base6_17 : Nat := baseWord 6 17
theorem init6_17 : initialOK (boxAt 6 17) (cachedGrid 6 17) base6_17 = true ∧
    basicTree 6 17 base6_17 = true := by
  have h : (initialOK (boxAt 6 17) (cachedGrid 6 17) base6_17 &&
      basicTree 6 17 base6_17) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_17 : Prepared 6 17 := Or.inr ⟨base6_17,init6_17⟩
def base6_18 : Nat := baseWord 6 18
theorem init6_18 : initialOK (boxAt 6 18) (cachedGrid 6 18) base6_18 = true ∧
    basicTree 6 18 base6_18 = true := by
  have h : (initialOK (boxAt 6 18) (cachedGrid 6 18) base6_18 &&
      basicTree 6 18 base6_18) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_18 : Prepared 6 18 := Or.inr ⟨base6_18,init6_18⟩
def base6_19 : Nat := baseWord 6 19
theorem init6_19 : initialOK (boxAt 6 19) (cachedGrid 6 19) base6_19 = true ∧
    basicTree 6 19 base6_19 = true := by
  have h : (initialOK (boxAt 6 19) (cachedGrid 6 19) base6_19 &&
      basicTree 6 19 base6_19) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_19 : Prepared 6 19 := Or.inr ⟨base6_19,init6_19⟩
def base6_20 : Nat := baseWord 6 20
theorem init6_20 : initialOK (boxAt 6 20) (cachedGrid 6 20) base6_20 = true ∧
    basicTree 6 20 base6_20 = true := by
  have h : (initialOK (boxAt 6 20) (cachedGrid 6 20) base6_20 &&
      basicTree 6 20 base6_20) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_20 : Prepared 6 20 := Or.inr ⟨base6_20,init6_20⟩
def base6_21 : Nat := baseWord 6 21
theorem init6_21 : initialOK (boxAt 6 21) (cachedGrid 6 21) base6_21 = true ∧
    basicTree 6 21 base6_21 = true := by
  have h : (initialOK (boxAt 6 21) (cachedGrid 6 21) base6_21 &&
      basicTree 6 21 base6_21) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_21 : Prepared 6 21 := Or.inr ⟨base6_21,init6_21⟩
def base6_22 : Nat := baseWord 6 22
theorem init6_22 : initialOK (boxAt 6 22) (cachedGrid 6 22) base6_22 = true ∧
    basicTree 6 22 base6_22 = true := by
  have h : (initialOK (boxAt 6 22) (cachedGrid 6 22) base6_22 &&
      basicTree 6 22 base6_22) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_22 : Prepared 6 22 := Or.inr ⟨base6_22,init6_22⟩
def base6_23 : Nat := baseWord 6 23
theorem init6_23 : initialOK (boxAt 6 23) (cachedGrid 6 23) base6_23 = true ∧
    basicTree 6 23 base6_23 = true := by
  have h : (initialOK (boxAt 6 23) (cachedGrid 6 23) base6_23 &&
      basicTree 6 23 base6_23) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_23 : Prepared 6 23 := Or.inr ⟨base6_23,init6_23⟩
def base6_24 : Nat := baseWord 6 24
theorem init6_24 : initialOK (boxAt 6 24) (cachedGrid 6 24) base6_24 = true ∧
    basicTree 6 24 base6_24 = true := by
  have h : (initialOK (boxAt 6 24) (cachedGrid 6 24) base6_24 &&
      basicTree 6 24 base6_24) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_24 : Prepared 6 24 := Or.inr ⟨base6_24,init6_24⟩
def base6_25 : Nat := baseWord 6 25
theorem init6_25 : initialOK (boxAt 6 25) (cachedGrid 6 25) base6_25 = true ∧
    basicTree 6 25 base6_25 = true := by
  have h : (initialOK (boxAt 6 25) (cachedGrid 6 25) base6_25 &&
      basicTree 6 25 base6_25) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_25 : Prepared 6 25 := Or.inr ⟨base6_25,init6_25⟩
def base6_26 : Nat := baseWord 6 26
theorem init6_26 : initialOK (boxAt 6 26) (cachedGrid 6 26) base6_26 = true ∧
    basicTree 6 26 base6_26 = true := by
  have h : (initialOK (boxAt 6 26) (cachedGrid 6 26) base6_26 &&
      basicTree 6 26 base6_26) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_26 : Prepared 6 26 := Or.inr ⟨base6_26,init6_26⟩
def base6_27 : Nat := baseWord 6 27
theorem init6_27 : initialOK (boxAt 6 27) (cachedGrid 6 27) base6_27 = true ∧
    basicTree 6 27 base6_27 = true := by
  have h : (initialOK (boxAt 6 27) (cachedGrid 6 27) base6_27 &&
      basicTree 6 27 base6_27) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_27 : Prepared 6 27 := Or.inr ⟨base6_27,init6_27⟩
def base6_28 : Nat := baseWord 6 28
theorem init6_28 : initialOK (boxAt 6 28) (cachedGrid 6 28) base6_28 = true ∧
    basicTree 6 28 base6_28 = true := by
  have h : (initialOK (boxAt 6 28) (cachedGrid 6 28) base6_28 &&
      basicTree 6 28 base6_28) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_28 : Prepared 6 28 := Or.inr ⟨base6_28,init6_28⟩
def base6_29 : Nat := baseWord 6 29
theorem init6_29 : initialOK (boxAt 6 29) (cachedGrid 6 29) base6_29 = true ∧
    basicTree 6 29 base6_29 = true := by
  have h : (initialOK (boxAt 6 29) (cachedGrid 6 29) base6_29 &&
      basicTree 6 29 base6_29) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_29 : Prepared 6 29 := Or.inr ⟨base6_29,init6_29⟩
def base6_30 : Nat := baseWord 6 30
theorem init6_30 : initialOK (boxAt 6 30) (cachedGrid 6 30) base6_30 = true ∧
    basicTree 6 30 base6_30 = true := by
  have h : (initialOK (boxAt 6 30) (cachedGrid 6 30) base6_30 &&
      basicTree 6 30 base6_30) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_30 : Prepared 6 30 := Or.inr ⟨base6_30,init6_30⟩
def base6_31 : Nat := baseWord 6 31
theorem init6_31 : initialOK (boxAt 6 31) (cachedGrid 6 31) base6_31 = true ∧
    basicTree 6 31 base6_31 = true := by
  have h : (initialOK (boxAt 6 31) (cachedGrid 6 31) base6_31 &&
      basicTree 6 31 base6_31) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_31 : Prepared 6 31 := Or.inr ⟨base6_31,init6_31⟩

end Stage8Universal.D512
