import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base72_16 : Nat := baseWord 72 16
theorem init72_16 : initialOK (boxAt 72 16) (cachedGrid 72 16) base72_16 = true ∧
    basicTree 72 16 base72_16 = true := by
  have h : (initialOK (boxAt 72 16) (cachedGrid 72 16) base72_16 &&
      basicTree 72 16 base72_16) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_16 : Prepared 72 16 := Or.inr ⟨base72_16,init72_16⟩
def base72_17 : Nat := baseWord 72 17
theorem init72_17 : initialOK (boxAt 72 17) (cachedGrid 72 17) base72_17 = true ∧
    basicTree 72 17 base72_17 = true := by
  have h : (initialOK (boxAt 72 17) (cachedGrid 72 17) base72_17 &&
      basicTree 72 17 base72_17) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_17 : Prepared 72 17 := Or.inr ⟨base72_17,init72_17⟩
def base72_18 : Nat := baseWord 72 18
theorem init72_18 : initialOK (boxAt 72 18) (cachedGrid 72 18) base72_18 = true ∧
    basicTree 72 18 base72_18 = true := by
  have h : (initialOK (boxAt 72 18) (cachedGrid 72 18) base72_18 &&
      basicTree 72 18 base72_18) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_18 : Prepared 72 18 := Or.inr ⟨base72_18,init72_18⟩
def base72_19 : Nat := baseWord 72 19
theorem init72_19 : initialOK (boxAt 72 19) (cachedGrid 72 19) base72_19 = true ∧
    basicTree 72 19 base72_19 = true := by
  have h : (initialOK (boxAt 72 19) (cachedGrid 72 19) base72_19 &&
      basicTree 72 19 base72_19) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_19 : Prepared 72 19 := Or.inr ⟨base72_19,init72_19⟩
def base72_20 : Nat := baseWord 72 20
theorem init72_20 : initialOK (boxAt 72 20) (cachedGrid 72 20) base72_20 = true ∧
    basicTree 72 20 base72_20 = true := by
  have h : (initialOK (boxAt 72 20) (cachedGrid 72 20) base72_20 &&
      basicTree 72 20 base72_20) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_20 : Prepared 72 20 := Or.inr ⟨base72_20,init72_20⟩
def base72_21 : Nat := baseWord 72 21
theorem init72_21 : initialOK (boxAt 72 21) (cachedGrid 72 21) base72_21 = true ∧
    basicTree 72 21 base72_21 = true := by
  have h : (initialOK (boxAt 72 21) (cachedGrid 72 21) base72_21 &&
      basicTree 72 21 base72_21) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_21 : Prepared 72 21 := Or.inr ⟨base72_21,init72_21⟩
def base72_22 : Nat := baseWord 72 22
theorem init72_22 : initialOK (boxAt 72 22) (cachedGrid 72 22) base72_22 = true ∧
    basicTree 72 22 base72_22 = true := by
  have h : (initialOK (boxAt 72 22) (cachedGrid 72 22) base72_22 &&
      basicTree 72 22 base72_22) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_22 : Prepared 72 22 := Or.inr ⟨base72_22,init72_22⟩
def base72_23 : Nat := baseWord 72 23
theorem init72_23 : initialOK (boxAt 72 23) (cachedGrid 72 23) base72_23 = true ∧
    basicTree 72 23 base72_23 = true := by
  have h : (initialOK (boxAt 72 23) (cachedGrid 72 23) base72_23 &&
      basicTree 72 23 base72_23) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_23 : Prepared 72 23 := Or.inr ⟨base72_23,init72_23⟩
def base72_24 : Nat := baseWord 72 24
theorem init72_24 : initialOK (boxAt 72 24) (cachedGrid 72 24) base72_24 = true ∧
    basicTree 72 24 base72_24 = true := by
  have h : (initialOK (boxAt 72 24) (cachedGrid 72 24) base72_24 &&
      basicTree 72 24 base72_24) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_24 : Prepared 72 24 := Or.inr ⟨base72_24,init72_24⟩
def base72_25 : Nat := baseWord 72 25
theorem init72_25 : initialOK (boxAt 72 25) (cachedGrid 72 25) base72_25 = true ∧
    basicTree 72 25 base72_25 = true := by
  have h : (initialOK (boxAt 72 25) (cachedGrid 72 25) base72_25 &&
      basicTree 72 25 base72_25) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_25 : Prepared 72 25 := Or.inr ⟨base72_25,init72_25⟩
def base72_26 : Nat := baseWord 72 26
theorem init72_26 : initialOK (boxAt 72 26) (cachedGrid 72 26) base72_26 = true ∧
    basicTree 72 26 base72_26 = true := by
  have h : (initialOK (boxAt 72 26) (cachedGrid 72 26) base72_26 &&
      basicTree 72 26 base72_26) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_26 : Prepared 72 26 := Or.inr ⟨base72_26,init72_26⟩
def base72_27 : Nat := baseWord 72 27
theorem init72_27 : initialOK (boxAt 72 27) (cachedGrid 72 27) base72_27 = true ∧
    basicTree 72 27 base72_27 = true := by
  have h : (initialOK (boxAt 72 27) (cachedGrid 72 27) base72_27 &&
      basicTree 72 27 base72_27) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_27 : Prepared 72 27 := Or.inr ⟨base72_27,init72_27⟩
def base72_28 : Nat := baseWord 72 28
theorem init72_28 : initialOK (boxAt 72 28) (cachedGrid 72 28) base72_28 = true ∧
    basicTree 72 28 base72_28 = true := by
  have h : (initialOK (boxAt 72 28) (cachedGrid 72 28) base72_28 &&
      basicTree 72 28 base72_28) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_28 : Prepared 72 28 := Or.inr ⟨base72_28,init72_28⟩
def base72_29 : Nat := baseWord 72 29
theorem init72_29 : initialOK (boxAt 72 29) (cachedGrid 72 29) base72_29 = true ∧
    basicTree 72 29 base72_29 = true := by
  have h : (initialOK (boxAt 72 29) (cachedGrid 72 29) base72_29 &&
      basicTree 72 29 base72_29) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_29 : Prepared 72 29 := Or.inr ⟨base72_29,init72_29⟩
def base72_30 : Nat := baseWord 72 30
theorem init72_30 : initialOK (boxAt 72 30) (cachedGrid 72 30) base72_30 = true ∧
    basicTree 72 30 base72_30 = true := by
  have h : (initialOK (boxAt 72 30) (cachedGrid 72 30) base72_30 &&
      basicTree 72 30 base72_30) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_30 : Prepared 72 30 := Or.inr ⟨base72_30,init72_30⟩
def base72_31 : Nat := baseWord 72 31
theorem init72_31 : initialOK (boxAt 72 31) (cachedGrid 72 31) base72_31 = true ∧
    basicTree 72 31 base72_31 = true := by
  have h : (initialOK (boxAt 72 31) (cachedGrid 72 31) base72_31 &&
      basicTree 72 31 base72_31) = true := by
    rw [basicTree, treeAt_row 72 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep72_31 : Prepared 72 31 := Or.inr ⟨base72_31,init72_31⟩

end Stage8Universal.D512
