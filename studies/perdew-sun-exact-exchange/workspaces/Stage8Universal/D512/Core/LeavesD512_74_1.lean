import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base74_16 : Nat := baseWord 74 16
theorem init74_16 : initialOK (boxAt 74 16) (cachedGrid 74 16) base74_16 = true ∧
    basicTree 74 16 base74_16 = true := by
  have h : (initialOK (boxAt 74 16) (cachedGrid 74 16) base74_16 &&
      basicTree 74 16 base74_16) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_16 : Prepared 74 16 := Or.inr ⟨base74_16,init74_16⟩
def base74_17 : Nat := baseWord 74 17
theorem init74_17 : initialOK (boxAt 74 17) (cachedGrid 74 17) base74_17 = true ∧
    basicTree 74 17 base74_17 = true := by
  have h : (initialOK (boxAt 74 17) (cachedGrid 74 17) base74_17 &&
      basicTree 74 17 base74_17) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_17 : Prepared 74 17 := Or.inr ⟨base74_17,init74_17⟩
def base74_18 : Nat := baseWord 74 18
theorem init74_18 : initialOK (boxAt 74 18) (cachedGrid 74 18) base74_18 = true ∧
    basicTree 74 18 base74_18 = true := by
  have h : (initialOK (boxAt 74 18) (cachedGrid 74 18) base74_18 &&
      basicTree 74 18 base74_18) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_18 : Prepared 74 18 := Or.inr ⟨base74_18,init74_18⟩
def base74_19 : Nat := baseWord 74 19
theorem init74_19 : initialOK (boxAt 74 19) (cachedGrid 74 19) base74_19 = true ∧
    basicTree 74 19 base74_19 = true := by
  have h : (initialOK (boxAt 74 19) (cachedGrid 74 19) base74_19 &&
      basicTree 74 19 base74_19) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_19 : Prepared 74 19 := Or.inr ⟨base74_19,init74_19⟩
def base74_20 : Nat := baseWord 74 20
theorem init74_20 : initialOK (boxAt 74 20) (cachedGrid 74 20) base74_20 = true ∧
    basicTree 74 20 base74_20 = true := by
  have h : (initialOK (boxAt 74 20) (cachedGrid 74 20) base74_20 &&
      basicTree 74 20 base74_20) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_20 : Prepared 74 20 := Or.inr ⟨base74_20,init74_20⟩
def base74_21 : Nat := baseWord 74 21
theorem init74_21 : initialOK (boxAt 74 21) (cachedGrid 74 21) base74_21 = true ∧
    basicTree 74 21 base74_21 = true := by
  have h : (initialOK (boxAt 74 21) (cachedGrid 74 21) base74_21 &&
      basicTree 74 21 base74_21) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_21 : Prepared 74 21 := Or.inr ⟨base74_21,init74_21⟩
def base74_22 : Nat := baseWord 74 22
theorem init74_22 : initialOK (boxAt 74 22) (cachedGrid 74 22) base74_22 = true ∧
    basicTree 74 22 base74_22 = true := by
  have h : (initialOK (boxAt 74 22) (cachedGrid 74 22) base74_22 &&
      basicTree 74 22 base74_22) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_22 : Prepared 74 22 := Or.inr ⟨base74_22,init74_22⟩
def base74_23 : Nat := baseWord 74 23
theorem init74_23 : initialOK (boxAt 74 23) (cachedGrid 74 23) base74_23 = true ∧
    basicTree 74 23 base74_23 = true := by
  have h : (initialOK (boxAt 74 23) (cachedGrid 74 23) base74_23 &&
      basicTree 74 23 base74_23) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_23 : Prepared 74 23 := Or.inr ⟨base74_23,init74_23⟩
def base74_24 : Nat := baseWord 74 24
theorem init74_24 : initialOK (boxAt 74 24) (cachedGrid 74 24) base74_24 = true ∧
    basicTree 74 24 base74_24 = true := by
  have h : (initialOK (boxAt 74 24) (cachedGrid 74 24) base74_24 &&
      basicTree 74 24 base74_24) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_24 : Prepared 74 24 := Or.inr ⟨base74_24,init74_24⟩
def base74_25 : Nat := baseWord 74 25
theorem init74_25 : initialOK (boxAt 74 25) (cachedGrid 74 25) base74_25 = true ∧
    basicTree 74 25 base74_25 = true := by
  have h : (initialOK (boxAt 74 25) (cachedGrid 74 25) base74_25 &&
      basicTree 74 25 base74_25) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_25 : Prepared 74 25 := Or.inr ⟨base74_25,init74_25⟩
def base74_26 : Nat := baseWord 74 26
theorem init74_26 : initialOK (boxAt 74 26) (cachedGrid 74 26) base74_26 = true ∧
    basicTree 74 26 base74_26 = true := by
  have h : (initialOK (boxAt 74 26) (cachedGrid 74 26) base74_26 &&
      basicTree 74 26 base74_26) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_26 : Prepared 74 26 := Or.inr ⟨base74_26,init74_26⟩
def base74_27 : Nat := baseWord 74 27
theorem init74_27 : initialOK (boxAt 74 27) (cachedGrid 74 27) base74_27 = true ∧
    basicTree 74 27 base74_27 = true := by
  have h : (initialOK (boxAt 74 27) (cachedGrid 74 27) base74_27 &&
      basicTree 74 27 base74_27) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_27 : Prepared 74 27 := Or.inr ⟨base74_27,init74_27⟩
def base74_28 : Nat := baseWord 74 28
theorem init74_28 : initialOK (boxAt 74 28) (cachedGrid 74 28) base74_28 = true ∧
    basicTree 74 28 base74_28 = true := by
  have h : (initialOK (boxAt 74 28) (cachedGrid 74 28) base74_28 &&
      basicTree 74 28 base74_28) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_28 : Prepared 74 28 := Or.inr ⟨base74_28,init74_28⟩
def base74_29 : Nat := baseWord 74 29
theorem init74_29 : initialOK (boxAt 74 29) (cachedGrid 74 29) base74_29 = true ∧
    basicTree 74 29 base74_29 = true := by
  have h : (initialOK (boxAt 74 29) (cachedGrid 74 29) base74_29 &&
      basicTree 74 29 base74_29) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_29 : Prepared 74 29 := Or.inr ⟨base74_29,init74_29⟩
def base74_30 : Nat := baseWord 74 30
theorem init74_30 : initialOK (boxAt 74 30) (cachedGrid 74 30) base74_30 = true ∧
    basicTree 74 30 base74_30 = true := by
  have h : (initialOK (boxAt 74 30) (cachedGrid 74 30) base74_30 &&
      basicTree 74 30 base74_30) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_30 : Prepared 74 30 := Or.inr ⟨base74_30,init74_30⟩
def base74_31 : Nat := baseWord 74 31
theorem init74_31 : initialOK (boxAt 74 31) (cachedGrid 74 31) base74_31 = true ∧
    basicTree 74 31 base74_31 = true := by
  have h : (initialOK (boxAt 74 31) (cachedGrid 74 31) base74_31 &&
      basicTree 74 31 base74_31) = true := by
    rw [basicTree, treeAt_row 74 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep74_31 : Prepared 74 31 := Or.inr ⟨base74_31,init74_31⟩

end Stage8Universal.D512
