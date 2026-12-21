import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_16 : Nat := baseWord 7 16
theorem init7_16 : initialOK (boxAt 7 16) (cachedGrid 7 16) base7_16 = true ∧
    basicTree 7 16 base7_16 = true := by
  have h : (initialOK (boxAt 7 16) (cachedGrid 7 16) base7_16 &&
      basicTree 7 16 base7_16) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_16 : Prepared 7 16 := Or.inr ⟨base7_16,init7_16⟩
def base7_17 : Nat := baseWord 7 17
theorem init7_17 : initialOK (boxAt 7 17) (cachedGrid 7 17) base7_17 = true ∧
    basicTree 7 17 base7_17 = true := by
  have h : (initialOK (boxAt 7 17) (cachedGrid 7 17) base7_17 &&
      basicTree 7 17 base7_17) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_17 : Prepared 7 17 := Or.inr ⟨base7_17,init7_17⟩
def base7_18 : Nat := baseWord 7 18
theorem init7_18 : initialOK (boxAt 7 18) (cachedGrid 7 18) base7_18 = true ∧
    basicTree 7 18 base7_18 = true := by
  have h : (initialOK (boxAt 7 18) (cachedGrid 7 18) base7_18 &&
      basicTree 7 18 base7_18) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_18 : Prepared 7 18 := Or.inr ⟨base7_18,init7_18⟩
def base7_19 : Nat := baseWord 7 19
theorem init7_19 : initialOK (boxAt 7 19) (cachedGrid 7 19) base7_19 = true ∧
    basicTree 7 19 base7_19 = true := by
  have h : (initialOK (boxAt 7 19) (cachedGrid 7 19) base7_19 &&
      basicTree 7 19 base7_19) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_19 : Prepared 7 19 := Or.inr ⟨base7_19,init7_19⟩
def base7_20 : Nat := baseWord 7 20
theorem init7_20 : initialOK (boxAt 7 20) (cachedGrid 7 20) base7_20 = true ∧
    basicTree 7 20 base7_20 = true := by
  have h : (initialOK (boxAt 7 20) (cachedGrid 7 20) base7_20 &&
      basicTree 7 20 base7_20) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_20 : Prepared 7 20 := Or.inr ⟨base7_20,init7_20⟩
def base7_21 : Nat := baseWord 7 21
theorem init7_21 : initialOK (boxAt 7 21) (cachedGrid 7 21) base7_21 = true ∧
    basicTree 7 21 base7_21 = true := by
  have h : (initialOK (boxAt 7 21) (cachedGrid 7 21) base7_21 &&
      basicTree 7 21 base7_21) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_21 : Prepared 7 21 := Or.inr ⟨base7_21,init7_21⟩
def base7_22 : Nat := baseWord 7 22
theorem init7_22 : initialOK (boxAt 7 22) (cachedGrid 7 22) base7_22 = true ∧
    basicTree 7 22 base7_22 = true := by
  have h : (initialOK (boxAt 7 22) (cachedGrid 7 22) base7_22 &&
      basicTree 7 22 base7_22) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_22 : Prepared 7 22 := Or.inr ⟨base7_22,init7_22⟩
def base7_23 : Nat := baseWord 7 23
theorem init7_23 : initialOK (boxAt 7 23) (cachedGrid 7 23) base7_23 = true ∧
    basicTree 7 23 base7_23 = true := by
  have h : (initialOK (boxAt 7 23) (cachedGrid 7 23) base7_23 &&
      basicTree 7 23 base7_23) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_23 : Prepared 7 23 := Or.inr ⟨base7_23,init7_23⟩
def base7_24 : Nat := baseWord 7 24
theorem init7_24 : initialOK (boxAt 7 24) (cachedGrid 7 24) base7_24 = true ∧
    basicTree 7 24 base7_24 = true := by
  have h : (initialOK (boxAt 7 24) (cachedGrid 7 24) base7_24 &&
      basicTree 7 24 base7_24) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_24 : Prepared 7 24 := Or.inr ⟨base7_24,init7_24⟩
def base7_25 : Nat := baseWord 7 25
theorem init7_25 : initialOK (boxAt 7 25) (cachedGrid 7 25) base7_25 = true ∧
    basicTree 7 25 base7_25 = true := by
  have h : (initialOK (boxAt 7 25) (cachedGrid 7 25) base7_25 &&
      basicTree 7 25 base7_25) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_25 : Prepared 7 25 := Or.inr ⟨base7_25,init7_25⟩
def base7_26 : Nat := baseWord 7 26
theorem init7_26 : initialOK (boxAt 7 26) (cachedGrid 7 26) base7_26 = true ∧
    basicTree 7 26 base7_26 = true := by
  have h : (initialOK (boxAt 7 26) (cachedGrid 7 26) base7_26 &&
      basicTree 7 26 base7_26) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_26 : Prepared 7 26 := Or.inr ⟨base7_26,init7_26⟩
def base7_27 : Nat := baseWord 7 27
theorem init7_27 : initialOK (boxAt 7 27) (cachedGrid 7 27) base7_27 = true ∧
    basicTree 7 27 base7_27 = true := by
  have h : (initialOK (boxAt 7 27) (cachedGrid 7 27) base7_27 &&
      basicTree 7 27 base7_27) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_27 : Prepared 7 27 := Or.inr ⟨base7_27,init7_27⟩
def base7_28 : Nat := baseWord 7 28
theorem init7_28 : initialOK (boxAt 7 28) (cachedGrid 7 28) base7_28 = true ∧
    basicTree 7 28 base7_28 = true := by
  have h : (initialOK (boxAt 7 28) (cachedGrid 7 28) base7_28 &&
      basicTree 7 28 base7_28) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_28 : Prepared 7 28 := Or.inr ⟨base7_28,init7_28⟩
def base7_29 : Nat := baseWord 7 29
theorem init7_29 : initialOK (boxAt 7 29) (cachedGrid 7 29) base7_29 = true ∧
    basicTree 7 29 base7_29 = true := by
  have h : (initialOK (boxAt 7 29) (cachedGrid 7 29) base7_29 &&
      basicTree 7 29 base7_29) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_29 : Prepared 7 29 := Or.inr ⟨base7_29,init7_29⟩
def base7_30 : Nat := baseWord 7 30
theorem init7_30 : initialOK (boxAt 7 30) (cachedGrid 7 30) base7_30 = true ∧
    basicTree 7 30 base7_30 = true := by
  have h : (initialOK (boxAt 7 30) (cachedGrid 7 30) base7_30 &&
      basicTree 7 30 base7_30) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_30 : Prepared 7 30 := Or.inr ⟨base7_30,init7_30⟩
def base7_31 : Nat := baseWord 7 31
theorem init7_31 : initialOK (boxAt 7 31) (cachedGrid 7 31) base7_31 = true ∧
    basicTree 7 31 base7_31 = true := by
  have h : (initialOK (boxAt 7 31) (cachedGrid 7 31) base7_31 &&
      basicTree 7 31 base7_31) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_31 : Prepared 7 31 := Or.inr ⟨base7_31,init7_31⟩

end Stage8Universal.D512
