import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base2_16 : Nat := baseWord 2 16
theorem init2_16 : initialOK (boxAt 2 16) (cachedGrid 2 16) base2_16 = true ∧
    basicTree 2 16 base2_16 = true := by
  have h : (initialOK (boxAt 2 16) (cachedGrid 2 16) base2_16 &&
      basicTree 2 16 base2_16) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_16 : Prepared 2 16 := Or.inr ⟨base2_16,init2_16⟩
def base2_17 : Nat := baseWord 2 17
theorem init2_17 : initialOK (boxAt 2 17) (cachedGrid 2 17) base2_17 = true ∧
    basicTree 2 17 base2_17 = true := by
  have h : (initialOK (boxAt 2 17) (cachedGrid 2 17) base2_17 &&
      basicTree 2 17 base2_17) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_17 : Prepared 2 17 := Or.inr ⟨base2_17,init2_17⟩
def base2_18 : Nat := baseWord 2 18
theorem init2_18 : initialOK (boxAt 2 18) (cachedGrid 2 18) base2_18 = true ∧
    basicTree 2 18 base2_18 = true := by
  have h : (initialOK (boxAt 2 18) (cachedGrid 2 18) base2_18 &&
      basicTree 2 18 base2_18) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_18 : Prepared 2 18 := Or.inr ⟨base2_18,init2_18⟩
def base2_19 : Nat := baseWord 2 19
theorem init2_19 : initialOK (boxAt 2 19) (cachedGrid 2 19) base2_19 = true ∧
    basicTree 2 19 base2_19 = true := by
  have h : (initialOK (boxAt 2 19) (cachedGrid 2 19) base2_19 &&
      basicTree 2 19 base2_19) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_19 : Prepared 2 19 := Or.inr ⟨base2_19,init2_19⟩
def base2_20 : Nat := baseWord 2 20
theorem init2_20 : initialOK (boxAt 2 20) (cachedGrid 2 20) base2_20 = true ∧
    basicTree 2 20 base2_20 = true := by
  have h : (initialOK (boxAt 2 20) (cachedGrid 2 20) base2_20 &&
      basicTree 2 20 base2_20) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_20 : Prepared 2 20 := Or.inr ⟨base2_20,init2_20⟩
def base2_21 : Nat := baseWord 2 21
theorem init2_21 : initialOK (boxAt 2 21) (cachedGrid 2 21) base2_21 = true ∧
    basicTree 2 21 base2_21 = true := by
  have h : (initialOK (boxAt 2 21) (cachedGrid 2 21) base2_21 &&
      basicTree 2 21 base2_21) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_21 : Prepared 2 21 := Or.inr ⟨base2_21,init2_21⟩
def base2_22 : Nat := baseWord 2 22
theorem init2_22 : initialOK (boxAt 2 22) (cachedGrid 2 22) base2_22 = true ∧
    basicTree 2 22 base2_22 = true := by
  have h : (initialOK (boxAt 2 22) (cachedGrid 2 22) base2_22 &&
      basicTree 2 22 base2_22) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_22 : Prepared 2 22 := Or.inr ⟨base2_22,init2_22⟩
def base2_23 : Nat := baseWord 2 23
theorem init2_23 : initialOK (boxAt 2 23) (cachedGrid 2 23) base2_23 = true ∧
    basicTree 2 23 base2_23 = true := by
  have h : (initialOK (boxAt 2 23) (cachedGrid 2 23) base2_23 &&
      basicTree 2 23 base2_23) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_23 : Prepared 2 23 := Or.inr ⟨base2_23,init2_23⟩
def base2_24 : Nat := baseWord 2 24
theorem init2_24 : initialOK (boxAt 2 24) (cachedGrid 2 24) base2_24 = true ∧
    basicTree 2 24 base2_24 = true := by
  have h : (initialOK (boxAt 2 24) (cachedGrid 2 24) base2_24 &&
      basicTree 2 24 base2_24) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_24 : Prepared 2 24 := Or.inr ⟨base2_24,init2_24⟩
def base2_25 : Nat := baseWord 2 25
theorem init2_25 : initialOK (boxAt 2 25) (cachedGrid 2 25) base2_25 = true ∧
    basicTree 2 25 base2_25 = true := by
  have h : (initialOK (boxAt 2 25) (cachedGrid 2 25) base2_25 &&
      basicTree 2 25 base2_25) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_25 : Prepared 2 25 := Or.inr ⟨base2_25,init2_25⟩
def base2_26 : Nat := baseWord 2 26
theorem init2_26 : initialOK (boxAt 2 26) (cachedGrid 2 26) base2_26 = true ∧
    basicTree 2 26 base2_26 = true := by
  have h : (initialOK (boxAt 2 26) (cachedGrid 2 26) base2_26 &&
      basicTree 2 26 base2_26) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_26 : Prepared 2 26 := Or.inr ⟨base2_26,init2_26⟩
def base2_27 : Nat := baseWord 2 27
theorem init2_27 : initialOK (boxAt 2 27) (cachedGrid 2 27) base2_27 = true ∧
    basicTree 2 27 base2_27 = true := by
  have h : (initialOK (boxAt 2 27) (cachedGrid 2 27) base2_27 &&
      basicTree 2 27 base2_27) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_27 : Prepared 2 27 := Or.inr ⟨base2_27,init2_27⟩
def base2_28 : Nat := baseWord 2 28
theorem init2_28 : initialOK (boxAt 2 28) (cachedGrid 2 28) base2_28 = true ∧
    basicTree 2 28 base2_28 = true := by
  have h : (initialOK (boxAt 2 28) (cachedGrid 2 28) base2_28 &&
      basicTree 2 28 base2_28) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_28 : Prepared 2 28 := Or.inr ⟨base2_28,init2_28⟩
def base2_29 : Nat := baseWord 2 29
theorem init2_29 : initialOK (boxAt 2 29) (cachedGrid 2 29) base2_29 = true ∧
    basicTree 2 29 base2_29 = true := by
  have h : (initialOK (boxAt 2 29) (cachedGrid 2 29) base2_29 &&
      basicTree 2 29 base2_29) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_29 : Prepared 2 29 := Or.inr ⟨base2_29,init2_29⟩
def base2_30 : Nat := baseWord 2 30
theorem init2_30 : initialOK (boxAt 2 30) (cachedGrid 2 30) base2_30 = true ∧
    basicTree 2 30 base2_30 = true := by
  have h : (initialOK (boxAt 2 30) (cachedGrid 2 30) base2_30 &&
      basicTree 2 30 base2_30) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_30 : Prepared 2 30 := Or.inr ⟨base2_30,init2_30⟩
def base2_31 : Nat := baseWord 2 31
theorem init2_31 : initialOK (boxAt 2 31) (cachedGrid 2 31) base2_31 = true ∧
    basicTree 2 31 base2_31 = true := by
  have h : (initialOK (boxAt 2 31) (cachedGrid 2 31) base2_31 &&
      basicTree 2 31 base2_31) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_31 : Prepared 2 31 := Or.inr ⟨base2_31,init2_31⟩

end Stage8Universal.D512
