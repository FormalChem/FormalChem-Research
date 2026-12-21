import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base14_16 : Nat := baseWord 14 16
theorem init14_16 : initialOK (boxAt 14 16) (cachedGrid 14 16) base14_16 = true ∧
    basicTree 14 16 base14_16 = true := by
  have h : (initialOK (boxAt 14 16) (cachedGrid 14 16) base14_16 &&
      basicTree 14 16 base14_16) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_16 : Prepared 14 16 := Or.inr ⟨base14_16,init14_16⟩
def base14_17 : Nat := baseWord 14 17
theorem init14_17 : initialOK (boxAt 14 17) (cachedGrid 14 17) base14_17 = true ∧
    basicTree 14 17 base14_17 = true := by
  have h : (initialOK (boxAt 14 17) (cachedGrid 14 17) base14_17 &&
      basicTree 14 17 base14_17) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_17 : Prepared 14 17 := Or.inr ⟨base14_17,init14_17⟩
def base14_18 : Nat := baseWord 14 18
theorem init14_18 : initialOK (boxAt 14 18) (cachedGrid 14 18) base14_18 = true ∧
    basicTree 14 18 base14_18 = true := by
  have h : (initialOK (boxAt 14 18) (cachedGrid 14 18) base14_18 &&
      basicTree 14 18 base14_18) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_18 : Prepared 14 18 := Or.inr ⟨base14_18,init14_18⟩
def base14_19 : Nat := baseWord 14 19
theorem init14_19 : initialOK (boxAt 14 19) (cachedGrid 14 19) base14_19 = true ∧
    basicTree 14 19 base14_19 = true := by
  have h : (initialOK (boxAt 14 19) (cachedGrid 14 19) base14_19 &&
      basicTree 14 19 base14_19) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_19 : Prepared 14 19 := Or.inr ⟨base14_19,init14_19⟩
def base14_20 : Nat := baseWord 14 20
theorem init14_20 : initialOK (boxAt 14 20) (cachedGrid 14 20) base14_20 = true ∧
    basicTree 14 20 base14_20 = true := by
  have h : (initialOK (boxAt 14 20) (cachedGrid 14 20) base14_20 &&
      basicTree 14 20 base14_20) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_20 : Prepared 14 20 := Or.inr ⟨base14_20,init14_20⟩
def base14_21 : Nat := baseWord 14 21
theorem init14_21 : initialOK (boxAt 14 21) (cachedGrid 14 21) base14_21 = true ∧
    basicTree 14 21 base14_21 = true := by
  have h : (initialOK (boxAt 14 21) (cachedGrid 14 21) base14_21 &&
      basicTree 14 21 base14_21) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_21 : Prepared 14 21 := Or.inr ⟨base14_21,init14_21⟩
def base14_22 : Nat := baseWord 14 22
theorem init14_22 : initialOK (boxAt 14 22) (cachedGrid 14 22) base14_22 = true ∧
    basicTree 14 22 base14_22 = true := by
  have h : (initialOK (boxAt 14 22) (cachedGrid 14 22) base14_22 &&
      basicTree 14 22 base14_22) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_22 : Prepared 14 22 := Or.inr ⟨base14_22,init14_22⟩
def base14_23 : Nat := baseWord 14 23
theorem init14_23 : initialOK (boxAt 14 23) (cachedGrid 14 23) base14_23 = true ∧
    basicTree 14 23 base14_23 = true := by
  have h : (initialOK (boxAt 14 23) (cachedGrid 14 23) base14_23 &&
      basicTree 14 23 base14_23) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_23 : Prepared 14 23 := Or.inr ⟨base14_23,init14_23⟩
def base14_24 : Nat := baseWord 14 24
theorem init14_24 : initialOK (boxAt 14 24) (cachedGrid 14 24) base14_24 = true ∧
    basicTree 14 24 base14_24 = true := by
  have h : (initialOK (boxAt 14 24) (cachedGrid 14 24) base14_24 &&
      basicTree 14 24 base14_24) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_24 : Prepared 14 24 := Or.inr ⟨base14_24,init14_24⟩
def base14_25 : Nat := baseWord 14 25
theorem init14_25 : initialOK (boxAt 14 25) (cachedGrid 14 25) base14_25 = true ∧
    basicTree 14 25 base14_25 = true := by
  have h : (initialOK (boxAt 14 25) (cachedGrid 14 25) base14_25 &&
      basicTree 14 25 base14_25) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_25 : Prepared 14 25 := Or.inr ⟨base14_25,init14_25⟩
def base14_26 : Nat := baseWord 14 26
theorem init14_26 : initialOK (boxAt 14 26) (cachedGrid 14 26) base14_26 = true ∧
    basicTree 14 26 base14_26 = true := by
  have h : (initialOK (boxAt 14 26) (cachedGrid 14 26) base14_26 &&
      basicTree 14 26 base14_26) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_26 : Prepared 14 26 := Or.inr ⟨base14_26,init14_26⟩
def base14_27 : Nat := baseWord 14 27
theorem init14_27 : initialOK (boxAt 14 27) (cachedGrid 14 27) base14_27 = true ∧
    basicTree 14 27 base14_27 = true := by
  have h : (initialOK (boxAt 14 27) (cachedGrid 14 27) base14_27 &&
      basicTree 14 27 base14_27) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_27 : Prepared 14 27 := Or.inr ⟨base14_27,init14_27⟩
def base14_28 : Nat := baseWord 14 28
theorem init14_28 : initialOK (boxAt 14 28) (cachedGrid 14 28) base14_28 = true ∧
    basicTree 14 28 base14_28 = true := by
  have h : (initialOK (boxAt 14 28) (cachedGrid 14 28) base14_28 &&
      basicTree 14 28 base14_28) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_28 : Prepared 14 28 := Or.inr ⟨base14_28,init14_28⟩
def base14_29 : Nat := baseWord 14 29
theorem init14_29 : initialOK (boxAt 14 29) (cachedGrid 14 29) base14_29 = true ∧
    basicTree 14 29 base14_29 = true := by
  have h : (initialOK (boxAt 14 29) (cachedGrid 14 29) base14_29 &&
      basicTree 14 29 base14_29) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_29 : Prepared 14 29 := Or.inr ⟨base14_29,init14_29⟩
def base14_30 : Nat := baseWord 14 30
theorem init14_30 : initialOK (boxAt 14 30) (cachedGrid 14 30) base14_30 = true ∧
    basicTree 14 30 base14_30 = true := by
  have h : (initialOK (boxAt 14 30) (cachedGrid 14 30) base14_30 &&
      basicTree 14 30 base14_30) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_30 : Prepared 14 30 := Or.inr ⟨base14_30,init14_30⟩
def base14_31 : Nat := baseWord 14 31
theorem init14_31 : initialOK (boxAt 14 31) (cachedGrid 14 31) base14_31 = true ∧
    basicTree 14 31 base14_31 = true := by
  have h : (initialOK (boxAt 14 31) (cachedGrid 14 31) base14_31 &&
      basicTree 14 31 base14_31) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_31 : Prepared 14 31 := Or.inr ⟨base14_31,init14_31⟩

end Stage8Universal.D512
