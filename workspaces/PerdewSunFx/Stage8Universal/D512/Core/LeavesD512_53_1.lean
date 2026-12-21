import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base53_16 : Nat := baseWord 53 16
theorem init53_16 : initialOK (boxAt 53 16) (cachedGrid 53 16) base53_16 = true ∧
    basicTree 53 16 base53_16 = true := by
  have h : (initialOK (boxAt 53 16) (cachedGrid 53 16) base53_16 &&
      basicTree 53 16 base53_16) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_16 : Prepared 53 16 := Or.inr ⟨base53_16,init53_16⟩
def base53_17 : Nat := baseWord 53 17
theorem init53_17 : initialOK (boxAt 53 17) (cachedGrid 53 17) base53_17 = true ∧
    basicTree 53 17 base53_17 = true := by
  have h : (initialOK (boxAt 53 17) (cachedGrid 53 17) base53_17 &&
      basicTree 53 17 base53_17) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_17 : Prepared 53 17 := Or.inr ⟨base53_17,init53_17⟩
def base53_18 : Nat := baseWord 53 18
theorem init53_18 : initialOK (boxAt 53 18) (cachedGrid 53 18) base53_18 = true ∧
    basicTree 53 18 base53_18 = true := by
  have h : (initialOK (boxAt 53 18) (cachedGrid 53 18) base53_18 &&
      basicTree 53 18 base53_18) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_18 : Prepared 53 18 := Or.inr ⟨base53_18,init53_18⟩
def base53_19 : Nat := baseWord 53 19
theorem init53_19 : initialOK (boxAt 53 19) (cachedGrid 53 19) base53_19 = true ∧
    basicTree 53 19 base53_19 = true := by
  have h : (initialOK (boxAt 53 19) (cachedGrid 53 19) base53_19 &&
      basicTree 53 19 base53_19) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_19 : Prepared 53 19 := Or.inr ⟨base53_19,init53_19⟩
def base53_20 : Nat := baseWord 53 20
theorem init53_20 : initialOK (boxAt 53 20) (cachedGrid 53 20) base53_20 = true ∧
    basicTree 53 20 base53_20 = true := by
  have h : (initialOK (boxAt 53 20) (cachedGrid 53 20) base53_20 &&
      basicTree 53 20 base53_20) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_20 : Prepared 53 20 := Or.inr ⟨base53_20,init53_20⟩
def base53_21 : Nat := baseWord 53 21
theorem init53_21 : initialOK (boxAt 53 21) (cachedGrid 53 21) base53_21 = true ∧
    basicTree 53 21 base53_21 = true := by
  have h : (initialOK (boxAt 53 21) (cachedGrid 53 21) base53_21 &&
      basicTree 53 21 base53_21) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_21 : Prepared 53 21 := Or.inr ⟨base53_21,init53_21⟩
def base53_22 : Nat := baseWord 53 22
theorem init53_22 : initialOK (boxAt 53 22) (cachedGrid 53 22) base53_22 = true ∧
    basicTree 53 22 base53_22 = true := by
  have h : (initialOK (boxAt 53 22) (cachedGrid 53 22) base53_22 &&
      basicTree 53 22 base53_22) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_22 : Prepared 53 22 := Or.inr ⟨base53_22,init53_22⟩
def base53_23 : Nat := baseWord 53 23
theorem init53_23 : initialOK (boxAt 53 23) (cachedGrid 53 23) base53_23 = true ∧
    basicTree 53 23 base53_23 = true := by
  have h : (initialOK (boxAt 53 23) (cachedGrid 53 23) base53_23 &&
      basicTree 53 23 base53_23) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_23 : Prepared 53 23 := Or.inr ⟨base53_23,init53_23⟩
def base53_24 : Nat := baseWord 53 24
theorem init53_24 : initialOK (boxAt 53 24) (cachedGrid 53 24) base53_24 = true ∧
    basicTree 53 24 base53_24 = true := by
  have h : (initialOK (boxAt 53 24) (cachedGrid 53 24) base53_24 &&
      basicTree 53 24 base53_24) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_24 : Prepared 53 24 := Or.inr ⟨base53_24,init53_24⟩
def base53_25 : Nat := baseWord 53 25
theorem init53_25 : initialOK (boxAt 53 25) (cachedGrid 53 25) base53_25 = true ∧
    basicTree 53 25 base53_25 = true := by
  have h : (initialOK (boxAt 53 25) (cachedGrid 53 25) base53_25 &&
      basicTree 53 25 base53_25) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_25 : Prepared 53 25 := Or.inr ⟨base53_25,init53_25⟩
def base53_26 : Nat := baseWord 53 26
theorem init53_26 : initialOK (boxAt 53 26) (cachedGrid 53 26) base53_26 = true ∧
    basicTree 53 26 base53_26 = true := by
  have h : (initialOK (boxAt 53 26) (cachedGrid 53 26) base53_26 &&
      basicTree 53 26 base53_26) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_26 : Prepared 53 26 := Or.inr ⟨base53_26,init53_26⟩
def base53_27 : Nat := baseWord 53 27
theorem init53_27 : initialOK (boxAt 53 27) (cachedGrid 53 27) base53_27 = true ∧
    basicTree 53 27 base53_27 = true := by
  have h : (initialOK (boxAt 53 27) (cachedGrid 53 27) base53_27 &&
      basicTree 53 27 base53_27) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_27 : Prepared 53 27 := Or.inr ⟨base53_27,init53_27⟩
def base53_28 : Nat := baseWord 53 28
theorem init53_28 : initialOK (boxAt 53 28) (cachedGrid 53 28) base53_28 = true ∧
    basicTree 53 28 base53_28 = true := by
  have h : (initialOK (boxAt 53 28) (cachedGrid 53 28) base53_28 &&
      basicTree 53 28 base53_28) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_28 : Prepared 53 28 := Or.inr ⟨base53_28,init53_28⟩
def base53_29 : Nat := baseWord 53 29
theorem init53_29 : initialOK (boxAt 53 29) (cachedGrid 53 29) base53_29 = true ∧
    basicTree 53 29 base53_29 = true := by
  have h : (initialOK (boxAt 53 29) (cachedGrid 53 29) base53_29 &&
      basicTree 53 29 base53_29) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_29 : Prepared 53 29 := Or.inr ⟨base53_29,init53_29⟩
def base53_30 : Nat := baseWord 53 30
theorem init53_30 : initialOK (boxAt 53 30) (cachedGrid 53 30) base53_30 = true ∧
    basicTree 53 30 base53_30 = true := by
  have h : (initialOK (boxAt 53 30) (cachedGrid 53 30) base53_30 &&
      basicTree 53 30 base53_30) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_30 : Prepared 53 30 := Or.inr ⟨base53_30,init53_30⟩
def base53_31 : Nat := baseWord 53 31
theorem init53_31 : initialOK (boxAt 53 31) (cachedGrid 53 31) base53_31 = true ∧
    basicTree 53 31 base53_31 = true := by
  have h : (initialOK (boxAt 53 31) (cachedGrid 53 31) base53_31 &&
      basicTree 53 31 base53_31) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_31 : Prepared 53 31 := Or.inr ⟨base53_31,init53_31⟩

end Stage8Universal.D512
