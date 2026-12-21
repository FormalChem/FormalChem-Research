import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base63_16 : Nat := baseWord 63 16
theorem init63_16 : initialOK (boxAt 63 16) (cachedGrid 63 16) base63_16 = true ∧
    basicTree 63 16 base63_16 = true := by
  have h : (initialOK (boxAt 63 16) (cachedGrid 63 16) base63_16 &&
      basicTree 63 16 base63_16) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_16 : Prepared 63 16 := Or.inr ⟨base63_16,init63_16⟩
def base63_17 : Nat := baseWord 63 17
theorem init63_17 : initialOK (boxAt 63 17) (cachedGrid 63 17) base63_17 = true ∧
    basicTree 63 17 base63_17 = true := by
  have h : (initialOK (boxAt 63 17) (cachedGrid 63 17) base63_17 &&
      basicTree 63 17 base63_17) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_17 : Prepared 63 17 := Or.inr ⟨base63_17,init63_17⟩
def base63_18 : Nat := baseWord 63 18
theorem init63_18 : initialOK (boxAt 63 18) (cachedGrid 63 18) base63_18 = true ∧
    basicTree 63 18 base63_18 = true := by
  have h : (initialOK (boxAt 63 18) (cachedGrid 63 18) base63_18 &&
      basicTree 63 18 base63_18) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_18 : Prepared 63 18 := Or.inr ⟨base63_18,init63_18⟩
def base63_19 : Nat := baseWord 63 19
theorem init63_19 : initialOK (boxAt 63 19) (cachedGrid 63 19) base63_19 = true ∧
    basicTree 63 19 base63_19 = true := by
  have h : (initialOK (boxAt 63 19) (cachedGrid 63 19) base63_19 &&
      basicTree 63 19 base63_19) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_19 : Prepared 63 19 := Or.inr ⟨base63_19,init63_19⟩
def base63_20 : Nat := baseWord 63 20
theorem init63_20 : initialOK (boxAt 63 20) (cachedGrid 63 20) base63_20 = true ∧
    basicTree 63 20 base63_20 = true := by
  have h : (initialOK (boxAt 63 20) (cachedGrid 63 20) base63_20 &&
      basicTree 63 20 base63_20) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_20 : Prepared 63 20 := Or.inr ⟨base63_20,init63_20⟩
def base63_21 : Nat := baseWord 63 21
theorem init63_21 : initialOK (boxAt 63 21) (cachedGrid 63 21) base63_21 = true ∧
    basicTree 63 21 base63_21 = true := by
  have h : (initialOK (boxAt 63 21) (cachedGrid 63 21) base63_21 &&
      basicTree 63 21 base63_21) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_21 : Prepared 63 21 := Or.inr ⟨base63_21,init63_21⟩
def base63_22 : Nat := baseWord 63 22
theorem init63_22 : initialOK (boxAt 63 22) (cachedGrid 63 22) base63_22 = true ∧
    basicTree 63 22 base63_22 = true := by
  have h : (initialOK (boxAt 63 22) (cachedGrid 63 22) base63_22 &&
      basicTree 63 22 base63_22) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_22 : Prepared 63 22 := Or.inr ⟨base63_22,init63_22⟩
def base63_23 : Nat := baseWord 63 23
theorem init63_23 : initialOK (boxAt 63 23) (cachedGrid 63 23) base63_23 = true ∧
    basicTree 63 23 base63_23 = true := by
  have h : (initialOK (boxAt 63 23) (cachedGrid 63 23) base63_23 &&
      basicTree 63 23 base63_23) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_23 : Prepared 63 23 := Or.inr ⟨base63_23,init63_23⟩
def base63_24 : Nat := baseWord 63 24
theorem init63_24 : initialOK (boxAt 63 24) (cachedGrid 63 24) base63_24 = true ∧
    basicTree 63 24 base63_24 = true := by
  have h : (initialOK (boxAt 63 24) (cachedGrid 63 24) base63_24 &&
      basicTree 63 24 base63_24) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_24 : Prepared 63 24 := Or.inr ⟨base63_24,init63_24⟩
def base63_25 : Nat := baseWord 63 25
theorem init63_25 : initialOK (boxAt 63 25) (cachedGrid 63 25) base63_25 = true ∧
    basicTree 63 25 base63_25 = true := by
  have h : (initialOK (boxAt 63 25) (cachedGrid 63 25) base63_25 &&
      basicTree 63 25 base63_25) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_25 : Prepared 63 25 := Or.inr ⟨base63_25,init63_25⟩
def base63_26 : Nat := baseWord 63 26
theorem init63_26 : initialOK (boxAt 63 26) (cachedGrid 63 26) base63_26 = true ∧
    basicTree 63 26 base63_26 = true := by
  have h : (initialOK (boxAt 63 26) (cachedGrid 63 26) base63_26 &&
      basicTree 63 26 base63_26) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_26 : Prepared 63 26 := Or.inr ⟨base63_26,init63_26⟩
def base63_27 : Nat := baseWord 63 27
theorem init63_27 : initialOK (boxAt 63 27) (cachedGrid 63 27) base63_27 = true ∧
    basicTree 63 27 base63_27 = true := by
  have h : (initialOK (boxAt 63 27) (cachedGrid 63 27) base63_27 &&
      basicTree 63 27 base63_27) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_27 : Prepared 63 27 := Or.inr ⟨base63_27,init63_27⟩
def base63_28 : Nat := baseWord 63 28
theorem init63_28 : initialOK (boxAt 63 28) (cachedGrid 63 28) base63_28 = true ∧
    basicTree 63 28 base63_28 = true := by
  have h : (initialOK (boxAt 63 28) (cachedGrid 63 28) base63_28 &&
      basicTree 63 28 base63_28) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_28 : Prepared 63 28 := Or.inr ⟨base63_28,init63_28⟩
def base63_29 : Nat := baseWord 63 29
theorem init63_29 : initialOK (boxAt 63 29) (cachedGrid 63 29) base63_29 = true ∧
    basicTree 63 29 base63_29 = true := by
  have h : (initialOK (boxAt 63 29) (cachedGrid 63 29) base63_29 &&
      basicTree 63 29 base63_29) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_29 : Prepared 63 29 := Or.inr ⟨base63_29,init63_29⟩
def base63_30 : Nat := baseWord 63 30
theorem init63_30 : initialOK (boxAt 63 30) (cachedGrid 63 30) base63_30 = true ∧
    basicTree 63 30 base63_30 = true := by
  have h : (initialOK (boxAt 63 30) (cachedGrid 63 30) base63_30 &&
      basicTree 63 30 base63_30) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_30 : Prepared 63 30 := Or.inr ⟨base63_30,init63_30⟩
def base63_31 : Nat := baseWord 63 31
theorem init63_31 : initialOK (boxAt 63 31) (cachedGrid 63 31) base63_31 = true ∧
    basicTree 63 31 base63_31 = true := by
  have h : (initialOK (boxAt 63 31) (cachedGrid 63 31) base63_31 &&
      basicTree 63 31 base63_31) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_31 : Prepared 63 31 := Or.inr ⟨base63_31,init63_31⟩

end Stage8Universal.D512
