import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base33_16 : Nat := baseWord 33 16
theorem init33_16 : initialOK (boxAt 33 16) (cachedGrid 33 16) base33_16 = true ∧
    basicTree 33 16 base33_16 = true := by
  have h : (initialOK (boxAt 33 16) (cachedGrid 33 16) base33_16 &&
      basicTree 33 16 base33_16) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_16 : Prepared 33 16 := Or.inr ⟨base33_16,init33_16⟩
def base33_17 : Nat := baseWord 33 17
theorem init33_17 : initialOK (boxAt 33 17) (cachedGrid 33 17) base33_17 = true ∧
    basicTree 33 17 base33_17 = true := by
  have h : (initialOK (boxAt 33 17) (cachedGrid 33 17) base33_17 &&
      basicTree 33 17 base33_17) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_17 : Prepared 33 17 := Or.inr ⟨base33_17,init33_17⟩
def base33_18 : Nat := baseWord 33 18
theorem init33_18 : initialOK (boxAt 33 18) (cachedGrid 33 18) base33_18 = true ∧
    basicTree 33 18 base33_18 = true := by
  have h : (initialOK (boxAt 33 18) (cachedGrid 33 18) base33_18 &&
      basicTree 33 18 base33_18) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_18 : Prepared 33 18 := Or.inr ⟨base33_18,init33_18⟩
def base33_19 : Nat := baseWord 33 19
theorem init33_19 : initialOK (boxAt 33 19) (cachedGrid 33 19) base33_19 = true ∧
    basicTree 33 19 base33_19 = true := by
  have h : (initialOK (boxAt 33 19) (cachedGrid 33 19) base33_19 &&
      basicTree 33 19 base33_19) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_19 : Prepared 33 19 := Or.inr ⟨base33_19,init33_19⟩
def base33_20 : Nat := baseWord 33 20
theorem init33_20 : initialOK (boxAt 33 20) (cachedGrid 33 20) base33_20 = true ∧
    basicTree 33 20 base33_20 = true := by
  have h : (initialOK (boxAt 33 20) (cachedGrid 33 20) base33_20 &&
      basicTree 33 20 base33_20) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_20 : Prepared 33 20 := Or.inr ⟨base33_20,init33_20⟩
def base33_21 : Nat := baseWord 33 21
theorem init33_21 : initialOK (boxAt 33 21) (cachedGrid 33 21) base33_21 = true ∧
    basicTree 33 21 base33_21 = true := by
  have h : (initialOK (boxAt 33 21) (cachedGrid 33 21) base33_21 &&
      basicTree 33 21 base33_21) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_21 : Prepared 33 21 := Or.inr ⟨base33_21,init33_21⟩
def base33_22 : Nat := baseWord 33 22
theorem init33_22 : initialOK (boxAt 33 22) (cachedGrid 33 22) base33_22 = true ∧
    basicTree 33 22 base33_22 = true := by
  have h : (initialOK (boxAt 33 22) (cachedGrid 33 22) base33_22 &&
      basicTree 33 22 base33_22) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_22 : Prepared 33 22 := Or.inr ⟨base33_22,init33_22⟩
def base33_23 : Nat := baseWord 33 23
theorem init33_23 : initialOK (boxAt 33 23) (cachedGrid 33 23) base33_23 = true ∧
    basicTree 33 23 base33_23 = true := by
  have h : (initialOK (boxAt 33 23) (cachedGrid 33 23) base33_23 &&
      basicTree 33 23 base33_23) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_23 : Prepared 33 23 := Or.inr ⟨base33_23,init33_23⟩
def base33_24 : Nat := baseWord 33 24
theorem init33_24 : initialOK (boxAt 33 24) (cachedGrid 33 24) base33_24 = true ∧
    basicTree 33 24 base33_24 = true := by
  have h : (initialOK (boxAt 33 24) (cachedGrid 33 24) base33_24 &&
      basicTree 33 24 base33_24) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_24 : Prepared 33 24 := Or.inr ⟨base33_24,init33_24⟩
def base33_25 : Nat := baseWord 33 25
theorem init33_25 : initialOK (boxAt 33 25) (cachedGrid 33 25) base33_25 = true ∧
    basicTree 33 25 base33_25 = true := by
  have h : (initialOK (boxAt 33 25) (cachedGrid 33 25) base33_25 &&
      basicTree 33 25 base33_25) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_25 : Prepared 33 25 := Or.inr ⟨base33_25,init33_25⟩
def base33_26 : Nat := baseWord 33 26
theorem init33_26 : initialOK (boxAt 33 26) (cachedGrid 33 26) base33_26 = true ∧
    basicTree 33 26 base33_26 = true := by
  have h : (initialOK (boxAt 33 26) (cachedGrid 33 26) base33_26 &&
      basicTree 33 26 base33_26) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_26 : Prepared 33 26 := Or.inr ⟨base33_26,init33_26⟩
def base33_27 : Nat := baseWord 33 27
theorem init33_27 : initialOK (boxAt 33 27) (cachedGrid 33 27) base33_27 = true ∧
    basicTree 33 27 base33_27 = true := by
  have h : (initialOK (boxAt 33 27) (cachedGrid 33 27) base33_27 &&
      basicTree 33 27 base33_27) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_27 : Prepared 33 27 := Or.inr ⟨base33_27,init33_27⟩
def base33_28 : Nat := baseWord 33 28
theorem init33_28 : initialOK (boxAt 33 28) (cachedGrid 33 28) base33_28 = true ∧
    basicTree 33 28 base33_28 = true := by
  have h : (initialOK (boxAt 33 28) (cachedGrid 33 28) base33_28 &&
      basicTree 33 28 base33_28) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_28 : Prepared 33 28 := Or.inr ⟨base33_28,init33_28⟩
def base33_29 : Nat := baseWord 33 29
theorem init33_29 : initialOK (boxAt 33 29) (cachedGrid 33 29) base33_29 = true ∧
    basicTree 33 29 base33_29 = true := by
  have h : (initialOK (boxAt 33 29) (cachedGrid 33 29) base33_29 &&
      basicTree 33 29 base33_29) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_29 : Prepared 33 29 := Or.inr ⟨base33_29,init33_29⟩
def base33_30 : Nat := baseWord 33 30
theorem init33_30 : initialOK (boxAt 33 30) (cachedGrid 33 30) base33_30 = true ∧
    basicTree 33 30 base33_30 = true := by
  have h : (initialOK (boxAt 33 30) (cachedGrid 33 30) base33_30 &&
      basicTree 33 30 base33_30) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_30 : Prepared 33 30 := Or.inr ⟨base33_30,init33_30⟩
def base33_31 : Nat := baseWord 33 31
theorem init33_31 : initialOK (boxAt 33 31) (cachedGrid 33 31) base33_31 = true ∧
    basicTree 33 31 base33_31 = true := by
  have h : (initialOK (boxAt 33 31) (cachedGrid 33 31) base33_31 &&
      basicTree 33 31 base33_31) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_31 : Prepared 33 31 := Or.inr ⟨base33_31,init33_31⟩

end Stage8Universal.D512
