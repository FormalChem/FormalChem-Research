import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base73_16 : Nat := baseWord 73 16
theorem init73_16 : initialOK (boxAt 73 16) (cachedGrid 73 16) base73_16 = true ∧
    basicTree 73 16 base73_16 = true := by
  have h : (initialOK (boxAt 73 16) (cachedGrid 73 16) base73_16 &&
      basicTree 73 16 base73_16) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_16 : Prepared 73 16 := Or.inr ⟨base73_16,init73_16⟩
def base73_17 : Nat := baseWord 73 17
theorem init73_17 : initialOK (boxAt 73 17) (cachedGrid 73 17) base73_17 = true ∧
    basicTree 73 17 base73_17 = true := by
  have h : (initialOK (boxAt 73 17) (cachedGrid 73 17) base73_17 &&
      basicTree 73 17 base73_17) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_17 : Prepared 73 17 := Or.inr ⟨base73_17,init73_17⟩
def base73_18 : Nat := baseWord 73 18
theorem init73_18 : initialOK (boxAt 73 18) (cachedGrid 73 18) base73_18 = true ∧
    basicTree 73 18 base73_18 = true := by
  have h : (initialOK (boxAt 73 18) (cachedGrid 73 18) base73_18 &&
      basicTree 73 18 base73_18) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_18 : Prepared 73 18 := Or.inr ⟨base73_18,init73_18⟩
def base73_19 : Nat := baseWord 73 19
theorem init73_19 : initialOK (boxAt 73 19) (cachedGrid 73 19) base73_19 = true ∧
    basicTree 73 19 base73_19 = true := by
  have h : (initialOK (boxAt 73 19) (cachedGrid 73 19) base73_19 &&
      basicTree 73 19 base73_19) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_19 : Prepared 73 19 := Or.inr ⟨base73_19,init73_19⟩
def base73_20 : Nat := baseWord 73 20
theorem init73_20 : initialOK (boxAt 73 20) (cachedGrid 73 20) base73_20 = true ∧
    basicTree 73 20 base73_20 = true := by
  have h : (initialOK (boxAt 73 20) (cachedGrid 73 20) base73_20 &&
      basicTree 73 20 base73_20) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_20 : Prepared 73 20 := Or.inr ⟨base73_20,init73_20⟩
def base73_21 : Nat := baseWord 73 21
theorem init73_21 : initialOK (boxAt 73 21) (cachedGrid 73 21) base73_21 = true ∧
    basicTree 73 21 base73_21 = true := by
  have h : (initialOK (boxAt 73 21) (cachedGrid 73 21) base73_21 &&
      basicTree 73 21 base73_21) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_21 : Prepared 73 21 := Or.inr ⟨base73_21,init73_21⟩
def base73_22 : Nat := baseWord 73 22
theorem init73_22 : initialOK (boxAt 73 22) (cachedGrid 73 22) base73_22 = true ∧
    basicTree 73 22 base73_22 = true := by
  have h : (initialOK (boxAt 73 22) (cachedGrid 73 22) base73_22 &&
      basicTree 73 22 base73_22) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_22 : Prepared 73 22 := Or.inr ⟨base73_22,init73_22⟩
def base73_23 : Nat := baseWord 73 23
theorem init73_23 : initialOK (boxAt 73 23) (cachedGrid 73 23) base73_23 = true ∧
    basicTree 73 23 base73_23 = true := by
  have h : (initialOK (boxAt 73 23) (cachedGrid 73 23) base73_23 &&
      basicTree 73 23 base73_23) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_23 : Prepared 73 23 := Or.inr ⟨base73_23,init73_23⟩
def base73_24 : Nat := baseWord 73 24
theorem init73_24 : initialOK (boxAt 73 24) (cachedGrid 73 24) base73_24 = true ∧
    basicTree 73 24 base73_24 = true := by
  have h : (initialOK (boxAt 73 24) (cachedGrid 73 24) base73_24 &&
      basicTree 73 24 base73_24) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_24 : Prepared 73 24 := Or.inr ⟨base73_24,init73_24⟩
def base73_25 : Nat := baseWord 73 25
theorem init73_25 : initialOK (boxAt 73 25) (cachedGrid 73 25) base73_25 = true ∧
    basicTree 73 25 base73_25 = true := by
  have h : (initialOK (boxAt 73 25) (cachedGrid 73 25) base73_25 &&
      basicTree 73 25 base73_25) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_25 : Prepared 73 25 := Or.inr ⟨base73_25,init73_25⟩
def base73_26 : Nat := baseWord 73 26
theorem init73_26 : initialOK (boxAt 73 26) (cachedGrid 73 26) base73_26 = true ∧
    basicTree 73 26 base73_26 = true := by
  have h : (initialOK (boxAt 73 26) (cachedGrid 73 26) base73_26 &&
      basicTree 73 26 base73_26) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_26 : Prepared 73 26 := Or.inr ⟨base73_26,init73_26⟩
def base73_27 : Nat := baseWord 73 27
theorem init73_27 : initialOK (boxAt 73 27) (cachedGrid 73 27) base73_27 = true ∧
    basicTree 73 27 base73_27 = true := by
  have h : (initialOK (boxAt 73 27) (cachedGrid 73 27) base73_27 &&
      basicTree 73 27 base73_27) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_27 : Prepared 73 27 := Or.inr ⟨base73_27,init73_27⟩
def base73_28 : Nat := baseWord 73 28
theorem init73_28 : initialOK (boxAt 73 28) (cachedGrid 73 28) base73_28 = true ∧
    basicTree 73 28 base73_28 = true := by
  have h : (initialOK (boxAt 73 28) (cachedGrid 73 28) base73_28 &&
      basicTree 73 28 base73_28) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_28 : Prepared 73 28 := Or.inr ⟨base73_28,init73_28⟩
def base73_29 : Nat := baseWord 73 29
theorem init73_29 : initialOK (boxAt 73 29) (cachedGrid 73 29) base73_29 = true ∧
    basicTree 73 29 base73_29 = true := by
  have h : (initialOK (boxAt 73 29) (cachedGrid 73 29) base73_29 &&
      basicTree 73 29 base73_29) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_29 : Prepared 73 29 := Or.inr ⟨base73_29,init73_29⟩
def base73_30 : Nat := baseWord 73 30
theorem init73_30 : initialOK (boxAt 73 30) (cachedGrid 73 30) base73_30 = true ∧
    basicTree 73 30 base73_30 = true := by
  have h : (initialOK (boxAt 73 30) (cachedGrid 73 30) base73_30 &&
      basicTree 73 30 base73_30) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_30 : Prepared 73 30 := Or.inr ⟨base73_30,init73_30⟩
def base73_31 : Nat := baseWord 73 31
theorem init73_31 : initialOK (boxAt 73 31) (cachedGrid 73 31) base73_31 = true ∧
    basicTree 73 31 base73_31 = true := by
  have h : (initialOK (boxAt 73 31) (cachedGrid 73 31) base73_31 &&
      basicTree 73 31 base73_31) = true := by
    rw [basicTree, treeAt_row 73 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep73_31 : Prepared 73 31 := Or.inr ⟨base73_31,init73_31⟩

end Stage8Universal.D512
