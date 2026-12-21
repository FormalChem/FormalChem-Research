import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base35_16 : Nat := baseWord 35 16
theorem init35_16 : initialOK (boxAt 35 16) (cachedGrid 35 16) base35_16 = true ∧
    basicTree 35 16 base35_16 = true := by
  have h : (initialOK (boxAt 35 16) (cachedGrid 35 16) base35_16 &&
      basicTree 35 16 base35_16) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_16 : Prepared 35 16 := Or.inr ⟨base35_16,init35_16⟩
def base35_17 : Nat := baseWord 35 17
theorem init35_17 : initialOK (boxAt 35 17) (cachedGrid 35 17) base35_17 = true ∧
    basicTree 35 17 base35_17 = true := by
  have h : (initialOK (boxAt 35 17) (cachedGrid 35 17) base35_17 &&
      basicTree 35 17 base35_17) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_17 : Prepared 35 17 := Or.inr ⟨base35_17,init35_17⟩
def base35_18 : Nat := baseWord 35 18
theorem init35_18 : initialOK (boxAt 35 18) (cachedGrid 35 18) base35_18 = true ∧
    basicTree 35 18 base35_18 = true := by
  have h : (initialOK (boxAt 35 18) (cachedGrid 35 18) base35_18 &&
      basicTree 35 18 base35_18) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_18 : Prepared 35 18 := Or.inr ⟨base35_18,init35_18⟩
def base35_19 : Nat := baseWord 35 19
theorem init35_19 : initialOK (boxAt 35 19) (cachedGrid 35 19) base35_19 = true ∧
    basicTree 35 19 base35_19 = true := by
  have h : (initialOK (boxAt 35 19) (cachedGrid 35 19) base35_19 &&
      basicTree 35 19 base35_19) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_19 : Prepared 35 19 := Or.inr ⟨base35_19,init35_19⟩
def base35_20 : Nat := baseWord 35 20
theorem init35_20 : initialOK (boxAt 35 20) (cachedGrid 35 20) base35_20 = true ∧
    basicTree 35 20 base35_20 = true := by
  have h : (initialOK (boxAt 35 20) (cachedGrid 35 20) base35_20 &&
      basicTree 35 20 base35_20) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_20 : Prepared 35 20 := Or.inr ⟨base35_20,init35_20⟩
def base35_21 : Nat := baseWord 35 21
theorem init35_21 : initialOK (boxAt 35 21) (cachedGrid 35 21) base35_21 = true ∧
    basicTree 35 21 base35_21 = true := by
  have h : (initialOK (boxAt 35 21) (cachedGrid 35 21) base35_21 &&
      basicTree 35 21 base35_21) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_21 : Prepared 35 21 := Or.inr ⟨base35_21,init35_21⟩
def base35_22 : Nat := baseWord 35 22
theorem init35_22 : initialOK (boxAt 35 22) (cachedGrid 35 22) base35_22 = true ∧
    basicTree 35 22 base35_22 = true := by
  have h : (initialOK (boxAt 35 22) (cachedGrid 35 22) base35_22 &&
      basicTree 35 22 base35_22) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_22 : Prepared 35 22 := Or.inr ⟨base35_22,init35_22⟩
def base35_23 : Nat := baseWord 35 23
theorem init35_23 : initialOK (boxAt 35 23) (cachedGrid 35 23) base35_23 = true ∧
    basicTree 35 23 base35_23 = true := by
  have h : (initialOK (boxAt 35 23) (cachedGrid 35 23) base35_23 &&
      basicTree 35 23 base35_23) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_23 : Prepared 35 23 := Or.inr ⟨base35_23,init35_23⟩
def base35_24 : Nat := baseWord 35 24
theorem init35_24 : initialOK (boxAt 35 24) (cachedGrid 35 24) base35_24 = true ∧
    basicTree 35 24 base35_24 = true := by
  have h : (initialOK (boxAt 35 24) (cachedGrid 35 24) base35_24 &&
      basicTree 35 24 base35_24) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_24 : Prepared 35 24 := Or.inr ⟨base35_24,init35_24⟩
def base35_25 : Nat := baseWord 35 25
theorem init35_25 : initialOK (boxAt 35 25) (cachedGrid 35 25) base35_25 = true ∧
    basicTree 35 25 base35_25 = true := by
  have h : (initialOK (boxAt 35 25) (cachedGrid 35 25) base35_25 &&
      basicTree 35 25 base35_25) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_25 : Prepared 35 25 := Or.inr ⟨base35_25,init35_25⟩
def base35_26 : Nat := baseWord 35 26
theorem init35_26 : initialOK (boxAt 35 26) (cachedGrid 35 26) base35_26 = true ∧
    basicTree 35 26 base35_26 = true := by
  have h : (initialOK (boxAt 35 26) (cachedGrid 35 26) base35_26 &&
      basicTree 35 26 base35_26) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_26 : Prepared 35 26 := Or.inr ⟨base35_26,init35_26⟩
def base35_27 : Nat := baseWord 35 27
theorem init35_27 : initialOK (boxAt 35 27) (cachedGrid 35 27) base35_27 = true ∧
    basicTree 35 27 base35_27 = true := by
  have h : (initialOK (boxAt 35 27) (cachedGrid 35 27) base35_27 &&
      basicTree 35 27 base35_27) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_27 : Prepared 35 27 := Or.inr ⟨base35_27,init35_27⟩
def base35_28 : Nat := baseWord 35 28
theorem init35_28 : initialOK (boxAt 35 28) (cachedGrid 35 28) base35_28 = true ∧
    basicTree 35 28 base35_28 = true := by
  have h : (initialOK (boxAt 35 28) (cachedGrid 35 28) base35_28 &&
      basicTree 35 28 base35_28) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_28 : Prepared 35 28 := Or.inr ⟨base35_28,init35_28⟩
def base35_29 : Nat := baseWord 35 29
theorem init35_29 : initialOK (boxAt 35 29) (cachedGrid 35 29) base35_29 = true ∧
    basicTree 35 29 base35_29 = true := by
  have h : (initialOK (boxAt 35 29) (cachedGrid 35 29) base35_29 &&
      basicTree 35 29 base35_29) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_29 : Prepared 35 29 := Or.inr ⟨base35_29,init35_29⟩
def base35_30 : Nat := baseWord 35 30
theorem init35_30 : initialOK (boxAt 35 30) (cachedGrid 35 30) base35_30 = true ∧
    basicTree 35 30 base35_30 = true := by
  have h : (initialOK (boxAt 35 30) (cachedGrid 35 30) base35_30 &&
      basicTree 35 30 base35_30) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_30 : Prepared 35 30 := Or.inr ⟨base35_30,init35_30⟩
def base35_31 : Nat := baseWord 35 31
theorem init35_31 : initialOK (boxAt 35 31) (cachedGrid 35 31) base35_31 = true ∧
    basicTree 35 31 base35_31 = true := by
  have h : (initialOK (boxAt 35 31) (cachedGrid 35 31) base35_31 &&
      basicTree 35 31 base35_31) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_31 : Prepared 35 31 := Or.inr ⟨base35_31,init35_31⟩

end Stage8Universal.D512
