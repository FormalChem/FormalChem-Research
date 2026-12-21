import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_16 : Nat := baseWord 1 16
theorem init1_16 : initialOK (boxAt 1 16) (cachedGrid 1 16) base1_16 = true ∧
    basicTree 1 16 base1_16 = true := by
  have h : (initialOK (boxAt 1 16) (cachedGrid 1 16) base1_16 &&
      basicTree 1 16 base1_16) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_16 : Prepared 1 16 := Or.inr ⟨base1_16,init1_16⟩
def base1_17 : Nat := baseWord 1 17
theorem init1_17 : initialOK (boxAt 1 17) (cachedGrid 1 17) base1_17 = true ∧
    basicTree 1 17 base1_17 = true := by
  have h : (initialOK (boxAt 1 17) (cachedGrid 1 17) base1_17 &&
      basicTree 1 17 base1_17) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_17 : Prepared 1 17 := Or.inr ⟨base1_17,init1_17⟩
def base1_18 : Nat := baseWord 1 18
theorem init1_18 : initialOK (boxAt 1 18) (cachedGrid 1 18) base1_18 = true ∧
    basicTree 1 18 base1_18 = true := by
  have h : (initialOK (boxAt 1 18) (cachedGrid 1 18) base1_18 &&
      basicTree 1 18 base1_18) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_18 : Prepared 1 18 := Or.inr ⟨base1_18,init1_18⟩
def base1_19 : Nat := baseWord 1 19
theorem init1_19 : initialOK (boxAt 1 19) (cachedGrid 1 19) base1_19 = true ∧
    basicTree 1 19 base1_19 = true := by
  have h : (initialOK (boxAt 1 19) (cachedGrid 1 19) base1_19 &&
      basicTree 1 19 base1_19) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_19 : Prepared 1 19 := Or.inr ⟨base1_19,init1_19⟩
def base1_20 : Nat := baseWord 1 20
theorem init1_20 : initialOK (boxAt 1 20) (cachedGrid 1 20) base1_20 = true ∧
    basicTree 1 20 base1_20 = true := by
  have h : (initialOK (boxAt 1 20) (cachedGrid 1 20) base1_20 &&
      basicTree 1 20 base1_20) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_20 : Prepared 1 20 := Or.inr ⟨base1_20,init1_20⟩
def base1_21 : Nat := baseWord 1 21
theorem init1_21 : initialOK (boxAt 1 21) (cachedGrid 1 21) base1_21 = true ∧
    basicTree 1 21 base1_21 = true := by
  have h : (initialOK (boxAt 1 21) (cachedGrid 1 21) base1_21 &&
      basicTree 1 21 base1_21) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_21 : Prepared 1 21 := Or.inr ⟨base1_21,init1_21⟩
def base1_22 : Nat := baseWord 1 22
theorem init1_22 : initialOK (boxAt 1 22) (cachedGrid 1 22) base1_22 = true ∧
    basicTree 1 22 base1_22 = true := by
  have h : (initialOK (boxAt 1 22) (cachedGrid 1 22) base1_22 &&
      basicTree 1 22 base1_22) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_22 : Prepared 1 22 := Or.inr ⟨base1_22,init1_22⟩
def base1_23 : Nat := baseWord 1 23
theorem init1_23 : initialOK (boxAt 1 23) (cachedGrid 1 23) base1_23 = true ∧
    basicTree 1 23 base1_23 = true := by
  have h : (initialOK (boxAt 1 23) (cachedGrid 1 23) base1_23 &&
      basicTree 1 23 base1_23) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_23 : Prepared 1 23 := Or.inr ⟨base1_23,init1_23⟩
def base1_24 : Nat := baseWord 1 24
theorem init1_24 : initialOK (boxAt 1 24) (cachedGrid 1 24) base1_24 = true ∧
    basicTree 1 24 base1_24 = true := by
  have h : (initialOK (boxAt 1 24) (cachedGrid 1 24) base1_24 &&
      basicTree 1 24 base1_24) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_24 : Prepared 1 24 := Or.inr ⟨base1_24,init1_24⟩
def base1_25 : Nat := baseWord 1 25
theorem init1_25 : initialOK (boxAt 1 25) (cachedGrid 1 25) base1_25 = true ∧
    basicTree 1 25 base1_25 = true := by
  have h : (initialOK (boxAt 1 25) (cachedGrid 1 25) base1_25 &&
      basicTree 1 25 base1_25) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_25 : Prepared 1 25 := Or.inr ⟨base1_25,init1_25⟩
def base1_26 : Nat := baseWord 1 26
theorem init1_26 : initialOK (boxAt 1 26) (cachedGrid 1 26) base1_26 = true ∧
    basicTree 1 26 base1_26 = true := by
  have h : (initialOK (boxAt 1 26) (cachedGrid 1 26) base1_26 &&
      basicTree 1 26 base1_26) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_26 : Prepared 1 26 := Or.inr ⟨base1_26,init1_26⟩
def base1_27 : Nat := baseWord 1 27
theorem init1_27 : initialOK (boxAt 1 27) (cachedGrid 1 27) base1_27 = true ∧
    basicTree 1 27 base1_27 = true := by
  have h : (initialOK (boxAt 1 27) (cachedGrid 1 27) base1_27 &&
      basicTree 1 27 base1_27) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_27 : Prepared 1 27 := Or.inr ⟨base1_27,init1_27⟩
def base1_28 : Nat := baseWord 1 28
theorem init1_28 : initialOK (boxAt 1 28) (cachedGrid 1 28) base1_28 = true ∧
    basicTree 1 28 base1_28 = true := by
  have h : (initialOK (boxAt 1 28) (cachedGrid 1 28) base1_28 &&
      basicTree 1 28 base1_28) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_28 : Prepared 1 28 := Or.inr ⟨base1_28,init1_28⟩
def base1_29 : Nat := baseWord 1 29
theorem init1_29 : initialOK (boxAt 1 29) (cachedGrid 1 29) base1_29 = true ∧
    basicTree 1 29 base1_29 = true := by
  have h : (initialOK (boxAt 1 29) (cachedGrid 1 29) base1_29 &&
      basicTree 1 29 base1_29) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_29 : Prepared 1 29 := Or.inr ⟨base1_29,init1_29⟩
def base1_30 : Nat := baseWord 1 30
theorem init1_30 : initialOK (boxAt 1 30) (cachedGrid 1 30) base1_30 = true ∧
    basicTree 1 30 base1_30 = true := by
  have h : (initialOK (boxAt 1 30) (cachedGrid 1 30) base1_30 &&
      basicTree 1 30 base1_30) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_30 : Prepared 1 30 := Or.inr ⟨base1_30,init1_30⟩
def base1_31 : Nat := baseWord 1 31
theorem init1_31 : initialOK (boxAt 1 31) (cachedGrid 1 31) base1_31 = true ∧
    basicTree 1 31 base1_31 = true := by
  have h : (initialOK (boxAt 1 31) (cachedGrid 1 31) base1_31 &&
      basicTree 1 31 base1_31) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_31 : Prepared 1 31 := Or.inr ⟨base1_31,init1_31⟩

end Stage8Universal.D512
