import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base29_16 : Nat := baseWord 29 16
theorem init29_16 : initialOK (boxAt 29 16) (cachedGrid 29 16) base29_16 = true ∧
    basicTree 29 16 base29_16 = true := by
  have h : (initialOK (boxAt 29 16) (cachedGrid 29 16) base29_16 &&
      basicTree 29 16 base29_16) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_16 : Prepared 29 16 := Or.inr ⟨base29_16,init29_16⟩
def base29_17 : Nat := baseWord 29 17
theorem init29_17 : initialOK (boxAt 29 17) (cachedGrid 29 17) base29_17 = true ∧
    basicTree 29 17 base29_17 = true := by
  have h : (initialOK (boxAt 29 17) (cachedGrid 29 17) base29_17 &&
      basicTree 29 17 base29_17) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_17 : Prepared 29 17 := Or.inr ⟨base29_17,init29_17⟩
def base29_18 : Nat := baseWord 29 18
theorem init29_18 : initialOK (boxAt 29 18) (cachedGrid 29 18) base29_18 = true ∧
    basicTree 29 18 base29_18 = true := by
  have h : (initialOK (boxAt 29 18) (cachedGrid 29 18) base29_18 &&
      basicTree 29 18 base29_18) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_18 : Prepared 29 18 := Or.inr ⟨base29_18,init29_18⟩
def base29_19 : Nat := baseWord 29 19
theorem init29_19 : initialOK (boxAt 29 19) (cachedGrid 29 19) base29_19 = true ∧
    basicTree 29 19 base29_19 = true := by
  have h : (initialOK (boxAt 29 19) (cachedGrid 29 19) base29_19 &&
      basicTree 29 19 base29_19) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_19 : Prepared 29 19 := Or.inr ⟨base29_19,init29_19⟩
def base29_20 : Nat := baseWord 29 20
theorem init29_20 : initialOK (boxAt 29 20) (cachedGrid 29 20) base29_20 = true ∧
    basicTree 29 20 base29_20 = true := by
  have h : (initialOK (boxAt 29 20) (cachedGrid 29 20) base29_20 &&
      basicTree 29 20 base29_20) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_20 : Prepared 29 20 := Or.inr ⟨base29_20,init29_20⟩
def base29_21 : Nat := baseWord 29 21
theorem init29_21 : initialOK (boxAt 29 21) (cachedGrid 29 21) base29_21 = true ∧
    basicTree 29 21 base29_21 = true := by
  have h : (initialOK (boxAt 29 21) (cachedGrid 29 21) base29_21 &&
      basicTree 29 21 base29_21) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_21 : Prepared 29 21 := Or.inr ⟨base29_21,init29_21⟩
def base29_22 : Nat := baseWord 29 22
theorem init29_22 : initialOK (boxAt 29 22) (cachedGrid 29 22) base29_22 = true ∧
    basicTree 29 22 base29_22 = true := by
  have h : (initialOK (boxAt 29 22) (cachedGrid 29 22) base29_22 &&
      basicTree 29 22 base29_22) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_22 : Prepared 29 22 := Or.inr ⟨base29_22,init29_22⟩
def base29_23 : Nat := baseWord 29 23
theorem init29_23 : initialOK (boxAt 29 23) (cachedGrid 29 23) base29_23 = true ∧
    basicTree 29 23 base29_23 = true := by
  have h : (initialOK (boxAt 29 23) (cachedGrid 29 23) base29_23 &&
      basicTree 29 23 base29_23) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_23 : Prepared 29 23 := Or.inr ⟨base29_23,init29_23⟩
def base29_24 : Nat := baseWord 29 24
theorem init29_24 : initialOK (boxAt 29 24) (cachedGrid 29 24) base29_24 = true ∧
    basicTree 29 24 base29_24 = true := by
  have h : (initialOK (boxAt 29 24) (cachedGrid 29 24) base29_24 &&
      basicTree 29 24 base29_24) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_24 : Prepared 29 24 := Or.inr ⟨base29_24,init29_24⟩
def base29_25 : Nat := baseWord 29 25
theorem init29_25 : initialOK (boxAt 29 25) (cachedGrid 29 25) base29_25 = true ∧
    basicTree 29 25 base29_25 = true := by
  have h : (initialOK (boxAt 29 25) (cachedGrid 29 25) base29_25 &&
      basicTree 29 25 base29_25) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_25 : Prepared 29 25 := Or.inr ⟨base29_25,init29_25⟩
def base29_26 : Nat := baseWord 29 26
theorem init29_26 : initialOK (boxAt 29 26) (cachedGrid 29 26) base29_26 = true ∧
    basicTree 29 26 base29_26 = true := by
  have h : (initialOK (boxAt 29 26) (cachedGrid 29 26) base29_26 &&
      basicTree 29 26 base29_26) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_26 : Prepared 29 26 := Or.inr ⟨base29_26,init29_26⟩
def base29_27 : Nat := baseWord 29 27
theorem init29_27 : initialOK (boxAt 29 27) (cachedGrid 29 27) base29_27 = true ∧
    basicTree 29 27 base29_27 = true := by
  have h : (initialOK (boxAt 29 27) (cachedGrid 29 27) base29_27 &&
      basicTree 29 27 base29_27) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_27 : Prepared 29 27 := Or.inr ⟨base29_27,init29_27⟩
def base29_28 : Nat := baseWord 29 28
theorem init29_28 : initialOK (boxAt 29 28) (cachedGrid 29 28) base29_28 = true ∧
    basicTree 29 28 base29_28 = true := by
  have h : (initialOK (boxAt 29 28) (cachedGrid 29 28) base29_28 &&
      basicTree 29 28 base29_28) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_28 : Prepared 29 28 := Or.inr ⟨base29_28,init29_28⟩
def base29_29 : Nat := baseWord 29 29
theorem init29_29 : initialOK (boxAt 29 29) (cachedGrid 29 29) base29_29 = true ∧
    basicTree 29 29 base29_29 = true := by
  have h : (initialOK (boxAt 29 29) (cachedGrid 29 29) base29_29 &&
      basicTree 29 29 base29_29) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_29 : Prepared 29 29 := Or.inr ⟨base29_29,init29_29⟩
def base29_30 : Nat := baseWord 29 30
theorem init29_30 : initialOK (boxAt 29 30) (cachedGrid 29 30) base29_30 = true ∧
    basicTree 29 30 base29_30 = true := by
  have h : (initialOK (boxAt 29 30) (cachedGrid 29 30) base29_30 &&
      basicTree 29 30 base29_30) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_30 : Prepared 29 30 := Or.inr ⟨base29_30,init29_30⟩
def base29_31 : Nat := baseWord 29 31
theorem init29_31 : initialOK (boxAt 29 31) (cachedGrid 29 31) base29_31 = true ∧
    basicTree 29 31 base29_31 = true := by
  have h : (initialOK (boxAt 29 31) (cachedGrid 29 31) base29_31 &&
      basicTree 29 31 base29_31) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_31 : Prepared 29 31 := Or.inr ⟨base29_31,init29_31⟩

end Stage8Universal.D512
