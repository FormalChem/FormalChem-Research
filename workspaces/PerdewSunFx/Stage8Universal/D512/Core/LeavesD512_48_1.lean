import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base48_16 : Nat := baseWord 48 16
theorem init48_16 : initialOK (boxAt 48 16) (cachedGrid 48 16) base48_16 = true ∧
    basicTree 48 16 base48_16 = true := by
  have h : (initialOK (boxAt 48 16) (cachedGrid 48 16) base48_16 &&
      basicTree 48 16 base48_16) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_16 : Prepared 48 16 := Or.inr ⟨base48_16,init48_16⟩
def base48_17 : Nat := baseWord 48 17
theorem init48_17 : initialOK (boxAt 48 17) (cachedGrid 48 17) base48_17 = true ∧
    basicTree 48 17 base48_17 = true := by
  have h : (initialOK (boxAt 48 17) (cachedGrid 48 17) base48_17 &&
      basicTree 48 17 base48_17) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_17 : Prepared 48 17 := Or.inr ⟨base48_17,init48_17⟩
def base48_18 : Nat := baseWord 48 18
theorem init48_18 : initialOK (boxAt 48 18) (cachedGrid 48 18) base48_18 = true ∧
    basicTree 48 18 base48_18 = true := by
  have h : (initialOK (boxAt 48 18) (cachedGrid 48 18) base48_18 &&
      basicTree 48 18 base48_18) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_18 : Prepared 48 18 := Or.inr ⟨base48_18,init48_18⟩
def base48_19 : Nat := baseWord 48 19
theorem init48_19 : initialOK (boxAt 48 19) (cachedGrid 48 19) base48_19 = true ∧
    basicTree 48 19 base48_19 = true := by
  have h : (initialOK (boxAt 48 19) (cachedGrid 48 19) base48_19 &&
      basicTree 48 19 base48_19) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_19 : Prepared 48 19 := Or.inr ⟨base48_19,init48_19⟩
def base48_20 : Nat := baseWord 48 20
theorem init48_20 : initialOK (boxAt 48 20) (cachedGrid 48 20) base48_20 = true ∧
    basicTree 48 20 base48_20 = true := by
  have h : (initialOK (boxAt 48 20) (cachedGrid 48 20) base48_20 &&
      basicTree 48 20 base48_20) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_20 : Prepared 48 20 := Or.inr ⟨base48_20,init48_20⟩
def base48_21 : Nat := baseWord 48 21
theorem init48_21 : initialOK (boxAt 48 21) (cachedGrid 48 21) base48_21 = true ∧
    basicTree 48 21 base48_21 = true := by
  have h : (initialOK (boxAt 48 21) (cachedGrid 48 21) base48_21 &&
      basicTree 48 21 base48_21) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_21 : Prepared 48 21 := Or.inr ⟨base48_21,init48_21⟩
def base48_22 : Nat := baseWord 48 22
theorem init48_22 : initialOK (boxAt 48 22) (cachedGrid 48 22) base48_22 = true ∧
    basicTree 48 22 base48_22 = true := by
  have h : (initialOK (boxAt 48 22) (cachedGrid 48 22) base48_22 &&
      basicTree 48 22 base48_22) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_22 : Prepared 48 22 := Or.inr ⟨base48_22,init48_22⟩
def base48_23 : Nat := baseWord 48 23
theorem init48_23 : initialOK (boxAt 48 23) (cachedGrid 48 23) base48_23 = true ∧
    basicTree 48 23 base48_23 = true := by
  have h : (initialOK (boxAt 48 23) (cachedGrid 48 23) base48_23 &&
      basicTree 48 23 base48_23) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_23 : Prepared 48 23 := Or.inr ⟨base48_23,init48_23⟩
def base48_24 : Nat := baseWord 48 24
theorem init48_24 : initialOK (boxAt 48 24) (cachedGrid 48 24) base48_24 = true ∧
    basicTree 48 24 base48_24 = true := by
  have h : (initialOK (boxAt 48 24) (cachedGrid 48 24) base48_24 &&
      basicTree 48 24 base48_24) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_24 : Prepared 48 24 := Or.inr ⟨base48_24,init48_24⟩
def base48_25 : Nat := baseWord 48 25
theorem init48_25 : initialOK (boxAt 48 25) (cachedGrid 48 25) base48_25 = true ∧
    basicTree 48 25 base48_25 = true := by
  have h : (initialOK (boxAt 48 25) (cachedGrid 48 25) base48_25 &&
      basicTree 48 25 base48_25) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_25 : Prepared 48 25 := Or.inr ⟨base48_25,init48_25⟩
def base48_26 : Nat := baseWord 48 26
theorem init48_26 : initialOK (boxAt 48 26) (cachedGrid 48 26) base48_26 = true ∧
    basicTree 48 26 base48_26 = true := by
  have h : (initialOK (boxAt 48 26) (cachedGrid 48 26) base48_26 &&
      basicTree 48 26 base48_26) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_26 : Prepared 48 26 := Or.inr ⟨base48_26,init48_26⟩
def base48_27 : Nat := baseWord 48 27
theorem init48_27 : initialOK (boxAt 48 27) (cachedGrid 48 27) base48_27 = true ∧
    basicTree 48 27 base48_27 = true := by
  have h : (initialOK (boxAt 48 27) (cachedGrid 48 27) base48_27 &&
      basicTree 48 27 base48_27) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_27 : Prepared 48 27 := Or.inr ⟨base48_27,init48_27⟩
def base48_28 : Nat := baseWord 48 28
theorem init48_28 : initialOK (boxAt 48 28) (cachedGrid 48 28) base48_28 = true ∧
    basicTree 48 28 base48_28 = true := by
  have h : (initialOK (boxAt 48 28) (cachedGrid 48 28) base48_28 &&
      basicTree 48 28 base48_28) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_28 : Prepared 48 28 := Or.inr ⟨base48_28,init48_28⟩
def base48_29 : Nat := baseWord 48 29
theorem init48_29 : initialOK (boxAt 48 29) (cachedGrid 48 29) base48_29 = true ∧
    basicTree 48 29 base48_29 = true := by
  have h : (initialOK (boxAt 48 29) (cachedGrid 48 29) base48_29 &&
      basicTree 48 29 base48_29) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_29 : Prepared 48 29 := Or.inr ⟨base48_29,init48_29⟩
def base48_30 : Nat := baseWord 48 30
theorem init48_30 : initialOK (boxAt 48 30) (cachedGrid 48 30) base48_30 = true ∧
    basicTree 48 30 base48_30 = true := by
  have h : (initialOK (boxAt 48 30) (cachedGrid 48 30) base48_30 &&
      basicTree 48 30 base48_30) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_30 : Prepared 48 30 := Or.inr ⟨base48_30,init48_30⟩
def base48_31 : Nat := baseWord 48 31
theorem init48_31 : initialOK (boxAt 48 31) (cachedGrid 48 31) base48_31 = true ∧
    basicTree 48 31 base48_31 = true := by
  have h : (initialOK (boxAt 48 31) (cachedGrid 48 31) base48_31 &&
      basicTree 48 31 base48_31) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_31 : Prepared 48 31 := Or.inr ⟨base48_31,init48_31⟩

end Stage8Universal.D512
