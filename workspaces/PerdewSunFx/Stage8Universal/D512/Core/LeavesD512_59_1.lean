import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base59_16 : Nat := baseWord 59 16
theorem init59_16 : initialOK (boxAt 59 16) (cachedGrid 59 16) base59_16 = true ∧
    basicTree 59 16 base59_16 = true := by
  have h : (initialOK (boxAt 59 16) (cachedGrid 59 16) base59_16 &&
      basicTree 59 16 base59_16) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_16 : Prepared 59 16 := Or.inr ⟨base59_16,init59_16⟩
def base59_17 : Nat := baseWord 59 17
theorem init59_17 : initialOK (boxAt 59 17) (cachedGrid 59 17) base59_17 = true ∧
    basicTree 59 17 base59_17 = true := by
  have h : (initialOK (boxAt 59 17) (cachedGrid 59 17) base59_17 &&
      basicTree 59 17 base59_17) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_17 : Prepared 59 17 := Or.inr ⟨base59_17,init59_17⟩
def base59_18 : Nat := baseWord 59 18
theorem init59_18 : initialOK (boxAt 59 18) (cachedGrid 59 18) base59_18 = true ∧
    basicTree 59 18 base59_18 = true := by
  have h : (initialOK (boxAt 59 18) (cachedGrid 59 18) base59_18 &&
      basicTree 59 18 base59_18) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_18 : Prepared 59 18 := Or.inr ⟨base59_18,init59_18⟩
def base59_19 : Nat := baseWord 59 19
theorem init59_19 : initialOK (boxAt 59 19) (cachedGrid 59 19) base59_19 = true ∧
    basicTree 59 19 base59_19 = true := by
  have h : (initialOK (boxAt 59 19) (cachedGrid 59 19) base59_19 &&
      basicTree 59 19 base59_19) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_19 : Prepared 59 19 := Or.inr ⟨base59_19,init59_19⟩
def base59_20 : Nat := baseWord 59 20
theorem init59_20 : initialOK (boxAt 59 20) (cachedGrid 59 20) base59_20 = true ∧
    basicTree 59 20 base59_20 = true := by
  have h : (initialOK (boxAt 59 20) (cachedGrid 59 20) base59_20 &&
      basicTree 59 20 base59_20) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_20 : Prepared 59 20 := Or.inr ⟨base59_20,init59_20⟩
def base59_21 : Nat := baseWord 59 21
theorem init59_21 : initialOK (boxAt 59 21) (cachedGrid 59 21) base59_21 = true ∧
    basicTree 59 21 base59_21 = true := by
  have h : (initialOK (boxAt 59 21) (cachedGrid 59 21) base59_21 &&
      basicTree 59 21 base59_21) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_21 : Prepared 59 21 := Or.inr ⟨base59_21,init59_21⟩
def base59_22 : Nat := baseWord 59 22
theorem init59_22 : initialOK (boxAt 59 22) (cachedGrid 59 22) base59_22 = true ∧
    basicTree 59 22 base59_22 = true := by
  have h : (initialOK (boxAt 59 22) (cachedGrid 59 22) base59_22 &&
      basicTree 59 22 base59_22) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_22 : Prepared 59 22 := Or.inr ⟨base59_22,init59_22⟩
def base59_23 : Nat := baseWord 59 23
theorem init59_23 : initialOK (boxAt 59 23) (cachedGrid 59 23) base59_23 = true ∧
    basicTree 59 23 base59_23 = true := by
  have h : (initialOK (boxAt 59 23) (cachedGrid 59 23) base59_23 &&
      basicTree 59 23 base59_23) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_23 : Prepared 59 23 := Or.inr ⟨base59_23,init59_23⟩
def base59_24 : Nat := baseWord 59 24
theorem init59_24 : initialOK (boxAt 59 24) (cachedGrid 59 24) base59_24 = true ∧
    basicTree 59 24 base59_24 = true := by
  have h : (initialOK (boxAt 59 24) (cachedGrid 59 24) base59_24 &&
      basicTree 59 24 base59_24) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_24 : Prepared 59 24 := Or.inr ⟨base59_24,init59_24⟩
def base59_25 : Nat := baseWord 59 25
theorem init59_25 : initialOK (boxAt 59 25) (cachedGrid 59 25) base59_25 = true ∧
    basicTree 59 25 base59_25 = true := by
  have h : (initialOK (boxAt 59 25) (cachedGrid 59 25) base59_25 &&
      basicTree 59 25 base59_25) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_25 : Prepared 59 25 := Or.inr ⟨base59_25,init59_25⟩
def base59_26 : Nat := baseWord 59 26
theorem init59_26 : initialOK (boxAt 59 26) (cachedGrid 59 26) base59_26 = true ∧
    basicTree 59 26 base59_26 = true := by
  have h : (initialOK (boxAt 59 26) (cachedGrid 59 26) base59_26 &&
      basicTree 59 26 base59_26) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_26 : Prepared 59 26 := Or.inr ⟨base59_26,init59_26⟩
def base59_27 : Nat := baseWord 59 27
theorem init59_27 : initialOK (boxAt 59 27) (cachedGrid 59 27) base59_27 = true ∧
    basicTree 59 27 base59_27 = true := by
  have h : (initialOK (boxAt 59 27) (cachedGrid 59 27) base59_27 &&
      basicTree 59 27 base59_27) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_27 : Prepared 59 27 := Or.inr ⟨base59_27,init59_27⟩
def base59_28 : Nat := baseWord 59 28
theorem init59_28 : initialOK (boxAt 59 28) (cachedGrid 59 28) base59_28 = true ∧
    basicTree 59 28 base59_28 = true := by
  have h : (initialOK (boxAt 59 28) (cachedGrid 59 28) base59_28 &&
      basicTree 59 28 base59_28) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_28 : Prepared 59 28 := Or.inr ⟨base59_28,init59_28⟩
def base59_29 : Nat := baseWord 59 29
theorem init59_29 : initialOK (boxAt 59 29) (cachedGrid 59 29) base59_29 = true ∧
    basicTree 59 29 base59_29 = true := by
  have h : (initialOK (boxAt 59 29) (cachedGrid 59 29) base59_29 &&
      basicTree 59 29 base59_29) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_29 : Prepared 59 29 := Or.inr ⟨base59_29,init59_29⟩
def base59_30 : Nat := baseWord 59 30
theorem init59_30 : initialOK (boxAt 59 30) (cachedGrid 59 30) base59_30 = true ∧
    basicTree 59 30 base59_30 = true := by
  have h : (initialOK (boxAt 59 30) (cachedGrid 59 30) base59_30 &&
      basicTree 59 30 base59_30) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_30 : Prepared 59 30 := Or.inr ⟨base59_30,init59_30⟩
def base59_31 : Nat := baseWord 59 31
theorem init59_31 : initialOK (boxAt 59 31) (cachedGrid 59 31) base59_31 = true ∧
    basicTree 59 31 base59_31 = true := by
  have h : (initialOK (boxAt 59 31) (cachedGrid 59 31) base59_31 &&
      basicTree 59 31 base59_31) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_31 : Prepared 59 31 := Or.inr ⟨base59_31,init59_31⟩

end Stage8Universal.D512
