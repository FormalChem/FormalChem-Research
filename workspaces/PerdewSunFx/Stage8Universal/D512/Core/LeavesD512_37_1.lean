import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base37_16 : Nat := baseWord 37 16
theorem init37_16 : initialOK (boxAt 37 16) (cachedGrid 37 16) base37_16 = true ∧
    basicTree 37 16 base37_16 = true := by
  have h : (initialOK (boxAt 37 16) (cachedGrid 37 16) base37_16 &&
      basicTree 37 16 base37_16) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_16 : Prepared 37 16 := Or.inr ⟨base37_16,init37_16⟩
def base37_17 : Nat := baseWord 37 17
theorem init37_17 : initialOK (boxAt 37 17) (cachedGrid 37 17) base37_17 = true ∧
    basicTree 37 17 base37_17 = true := by
  have h : (initialOK (boxAt 37 17) (cachedGrid 37 17) base37_17 &&
      basicTree 37 17 base37_17) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_17 : Prepared 37 17 := Or.inr ⟨base37_17,init37_17⟩
def base37_18 : Nat := baseWord 37 18
theorem init37_18 : initialOK (boxAt 37 18) (cachedGrid 37 18) base37_18 = true ∧
    basicTree 37 18 base37_18 = true := by
  have h : (initialOK (boxAt 37 18) (cachedGrid 37 18) base37_18 &&
      basicTree 37 18 base37_18) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_18 : Prepared 37 18 := Or.inr ⟨base37_18,init37_18⟩
def base37_19 : Nat := baseWord 37 19
theorem init37_19 : initialOK (boxAt 37 19) (cachedGrid 37 19) base37_19 = true ∧
    basicTree 37 19 base37_19 = true := by
  have h : (initialOK (boxAt 37 19) (cachedGrid 37 19) base37_19 &&
      basicTree 37 19 base37_19) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_19 : Prepared 37 19 := Or.inr ⟨base37_19,init37_19⟩
def base37_20 : Nat := baseWord 37 20
theorem init37_20 : initialOK (boxAt 37 20) (cachedGrid 37 20) base37_20 = true ∧
    basicTree 37 20 base37_20 = true := by
  have h : (initialOK (boxAt 37 20) (cachedGrid 37 20) base37_20 &&
      basicTree 37 20 base37_20) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_20 : Prepared 37 20 := Or.inr ⟨base37_20,init37_20⟩
def base37_21 : Nat := baseWord 37 21
theorem init37_21 : initialOK (boxAt 37 21) (cachedGrid 37 21) base37_21 = true ∧
    basicTree 37 21 base37_21 = true := by
  have h : (initialOK (boxAt 37 21) (cachedGrid 37 21) base37_21 &&
      basicTree 37 21 base37_21) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_21 : Prepared 37 21 := Or.inr ⟨base37_21,init37_21⟩
def base37_22 : Nat := baseWord 37 22
theorem init37_22 : initialOK (boxAt 37 22) (cachedGrid 37 22) base37_22 = true ∧
    basicTree 37 22 base37_22 = true := by
  have h : (initialOK (boxAt 37 22) (cachedGrid 37 22) base37_22 &&
      basicTree 37 22 base37_22) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_22 : Prepared 37 22 := Or.inr ⟨base37_22,init37_22⟩
def base37_23 : Nat := baseWord 37 23
theorem init37_23 : initialOK (boxAt 37 23) (cachedGrid 37 23) base37_23 = true ∧
    basicTree 37 23 base37_23 = true := by
  have h : (initialOK (boxAt 37 23) (cachedGrid 37 23) base37_23 &&
      basicTree 37 23 base37_23) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_23 : Prepared 37 23 := Or.inr ⟨base37_23,init37_23⟩
def base37_24 : Nat := baseWord 37 24
theorem init37_24 : initialOK (boxAt 37 24) (cachedGrid 37 24) base37_24 = true ∧
    basicTree 37 24 base37_24 = true := by
  have h : (initialOK (boxAt 37 24) (cachedGrid 37 24) base37_24 &&
      basicTree 37 24 base37_24) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_24 : Prepared 37 24 := Or.inr ⟨base37_24,init37_24⟩
def base37_25 : Nat := baseWord 37 25
theorem init37_25 : initialOK (boxAt 37 25) (cachedGrid 37 25) base37_25 = true ∧
    basicTree 37 25 base37_25 = true := by
  have h : (initialOK (boxAt 37 25) (cachedGrid 37 25) base37_25 &&
      basicTree 37 25 base37_25) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_25 : Prepared 37 25 := Or.inr ⟨base37_25,init37_25⟩
def base37_26 : Nat := baseWord 37 26
theorem init37_26 : initialOK (boxAt 37 26) (cachedGrid 37 26) base37_26 = true ∧
    basicTree 37 26 base37_26 = true := by
  have h : (initialOK (boxAt 37 26) (cachedGrid 37 26) base37_26 &&
      basicTree 37 26 base37_26) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_26 : Prepared 37 26 := Or.inr ⟨base37_26,init37_26⟩
def base37_27 : Nat := baseWord 37 27
theorem init37_27 : initialOK (boxAt 37 27) (cachedGrid 37 27) base37_27 = true ∧
    basicTree 37 27 base37_27 = true := by
  have h : (initialOK (boxAt 37 27) (cachedGrid 37 27) base37_27 &&
      basicTree 37 27 base37_27) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_27 : Prepared 37 27 := Or.inr ⟨base37_27,init37_27⟩
def base37_28 : Nat := baseWord 37 28
theorem init37_28 : initialOK (boxAt 37 28) (cachedGrid 37 28) base37_28 = true ∧
    basicTree 37 28 base37_28 = true := by
  have h : (initialOK (boxAt 37 28) (cachedGrid 37 28) base37_28 &&
      basicTree 37 28 base37_28) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_28 : Prepared 37 28 := Or.inr ⟨base37_28,init37_28⟩
def base37_29 : Nat := baseWord 37 29
theorem init37_29 : initialOK (boxAt 37 29) (cachedGrid 37 29) base37_29 = true ∧
    basicTree 37 29 base37_29 = true := by
  have h : (initialOK (boxAt 37 29) (cachedGrid 37 29) base37_29 &&
      basicTree 37 29 base37_29) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_29 : Prepared 37 29 := Or.inr ⟨base37_29,init37_29⟩
def base37_30 : Nat := baseWord 37 30
theorem init37_30 : initialOK (boxAt 37 30) (cachedGrid 37 30) base37_30 = true ∧
    basicTree 37 30 base37_30 = true := by
  have h : (initialOK (boxAt 37 30) (cachedGrid 37 30) base37_30 &&
      basicTree 37 30 base37_30) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_30 : Prepared 37 30 := Or.inr ⟨base37_30,init37_30⟩
def base37_31 : Nat := baseWord 37 31
theorem init37_31 : initialOK (boxAt 37 31) (cachedGrid 37 31) base37_31 = true ∧
    basicTree 37 31 base37_31 = true := by
  have h : (initialOK (boxAt 37 31) (cachedGrid 37 31) base37_31 &&
      basicTree 37 31 base37_31) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_31 : Prepared 37 31 := Or.inr ⟨base37_31,init37_31⟩

end Stage8Universal.D512
