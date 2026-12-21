import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base21_16 : Nat := baseWord 21 16
theorem init21_16 : initialOK (boxAt 21 16) (cachedGrid 21 16) base21_16 = true ∧
    basicTree 21 16 base21_16 = true := by
  have h : (initialOK (boxAt 21 16) (cachedGrid 21 16) base21_16 &&
      basicTree 21 16 base21_16) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_16 : Prepared 21 16 := Or.inr ⟨base21_16,init21_16⟩
def base21_17 : Nat := baseWord 21 17
theorem init21_17 : initialOK (boxAt 21 17) (cachedGrid 21 17) base21_17 = true ∧
    basicTree 21 17 base21_17 = true := by
  have h : (initialOK (boxAt 21 17) (cachedGrid 21 17) base21_17 &&
      basicTree 21 17 base21_17) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_17 : Prepared 21 17 := Or.inr ⟨base21_17,init21_17⟩
def base21_18 : Nat := baseWord 21 18
theorem init21_18 : initialOK (boxAt 21 18) (cachedGrid 21 18) base21_18 = true ∧
    basicTree 21 18 base21_18 = true := by
  have h : (initialOK (boxAt 21 18) (cachedGrid 21 18) base21_18 &&
      basicTree 21 18 base21_18) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_18 : Prepared 21 18 := Or.inr ⟨base21_18,init21_18⟩
def base21_19 : Nat := baseWord 21 19
theorem init21_19 : initialOK (boxAt 21 19) (cachedGrid 21 19) base21_19 = true ∧
    basicTree 21 19 base21_19 = true := by
  have h : (initialOK (boxAt 21 19) (cachedGrid 21 19) base21_19 &&
      basicTree 21 19 base21_19) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_19 : Prepared 21 19 := Or.inr ⟨base21_19,init21_19⟩
def base21_20 : Nat := baseWord 21 20
theorem init21_20 : initialOK (boxAt 21 20) (cachedGrid 21 20) base21_20 = true ∧
    basicTree 21 20 base21_20 = true := by
  have h : (initialOK (boxAt 21 20) (cachedGrid 21 20) base21_20 &&
      basicTree 21 20 base21_20) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_20 : Prepared 21 20 := Or.inr ⟨base21_20,init21_20⟩
def base21_21 : Nat := baseWord 21 21
theorem init21_21 : initialOK (boxAt 21 21) (cachedGrid 21 21) base21_21 = true ∧
    basicTree 21 21 base21_21 = true := by
  have h : (initialOK (boxAt 21 21) (cachedGrid 21 21) base21_21 &&
      basicTree 21 21 base21_21) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_21 : Prepared 21 21 := Or.inr ⟨base21_21,init21_21⟩
def base21_22 : Nat := baseWord 21 22
theorem init21_22 : initialOK (boxAt 21 22) (cachedGrid 21 22) base21_22 = true ∧
    basicTree 21 22 base21_22 = true := by
  have h : (initialOK (boxAt 21 22) (cachedGrid 21 22) base21_22 &&
      basicTree 21 22 base21_22) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_22 : Prepared 21 22 := Or.inr ⟨base21_22,init21_22⟩
def base21_23 : Nat := baseWord 21 23
theorem init21_23 : initialOK (boxAt 21 23) (cachedGrid 21 23) base21_23 = true ∧
    basicTree 21 23 base21_23 = true := by
  have h : (initialOK (boxAt 21 23) (cachedGrid 21 23) base21_23 &&
      basicTree 21 23 base21_23) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_23 : Prepared 21 23 := Or.inr ⟨base21_23,init21_23⟩
def base21_24 : Nat := baseWord 21 24
theorem init21_24 : initialOK (boxAt 21 24) (cachedGrid 21 24) base21_24 = true ∧
    basicTree 21 24 base21_24 = true := by
  have h : (initialOK (boxAt 21 24) (cachedGrid 21 24) base21_24 &&
      basicTree 21 24 base21_24) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_24 : Prepared 21 24 := Or.inr ⟨base21_24,init21_24⟩
def base21_25 : Nat := baseWord 21 25
theorem init21_25 : initialOK (boxAt 21 25) (cachedGrid 21 25) base21_25 = true ∧
    basicTree 21 25 base21_25 = true := by
  have h : (initialOK (boxAt 21 25) (cachedGrid 21 25) base21_25 &&
      basicTree 21 25 base21_25) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_25 : Prepared 21 25 := Or.inr ⟨base21_25,init21_25⟩
def base21_26 : Nat := baseWord 21 26
theorem init21_26 : initialOK (boxAt 21 26) (cachedGrid 21 26) base21_26 = true ∧
    basicTree 21 26 base21_26 = true := by
  have h : (initialOK (boxAt 21 26) (cachedGrid 21 26) base21_26 &&
      basicTree 21 26 base21_26) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_26 : Prepared 21 26 := Or.inr ⟨base21_26,init21_26⟩
def base21_27 : Nat := baseWord 21 27
theorem init21_27 : initialOK (boxAt 21 27) (cachedGrid 21 27) base21_27 = true ∧
    basicTree 21 27 base21_27 = true := by
  have h : (initialOK (boxAt 21 27) (cachedGrid 21 27) base21_27 &&
      basicTree 21 27 base21_27) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_27 : Prepared 21 27 := Or.inr ⟨base21_27,init21_27⟩
def base21_28 : Nat := baseWord 21 28
theorem init21_28 : initialOK (boxAt 21 28) (cachedGrid 21 28) base21_28 = true ∧
    basicTree 21 28 base21_28 = true := by
  have h : (initialOK (boxAt 21 28) (cachedGrid 21 28) base21_28 &&
      basicTree 21 28 base21_28) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_28 : Prepared 21 28 := Or.inr ⟨base21_28,init21_28⟩
def base21_29 : Nat := baseWord 21 29
theorem init21_29 : initialOK (boxAt 21 29) (cachedGrid 21 29) base21_29 = true ∧
    basicTree 21 29 base21_29 = true := by
  have h : (initialOK (boxAt 21 29) (cachedGrid 21 29) base21_29 &&
      basicTree 21 29 base21_29) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_29 : Prepared 21 29 := Or.inr ⟨base21_29,init21_29⟩
def base21_30 : Nat := baseWord 21 30
theorem init21_30 : initialOK (boxAt 21 30) (cachedGrid 21 30) base21_30 = true ∧
    basicTree 21 30 base21_30 = true := by
  have h : (initialOK (boxAt 21 30) (cachedGrid 21 30) base21_30 &&
      basicTree 21 30 base21_30) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_30 : Prepared 21 30 := Or.inr ⟨base21_30,init21_30⟩
def base21_31 : Nat := baseWord 21 31
theorem init21_31 : initialOK (boxAt 21 31) (cachedGrid 21 31) base21_31 = true ∧
    basicTree 21 31 base21_31 = true := by
  have h : (initialOK (boxAt 21 31) (cachedGrid 21 31) base21_31 &&
      basicTree 21 31 base21_31) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_31 : Prepared 21 31 := Or.inr ⟨base21_31,init21_31⟩

end Stage8Universal.D512
