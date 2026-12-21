import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base42_16 : Nat := baseWord 42 16
theorem init42_16 : initialOK (boxAt 42 16) (cachedGrid 42 16) base42_16 = true ∧
    basicTree 42 16 base42_16 = true := by
  have h : (initialOK (boxAt 42 16) (cachedGrid 42 16) base42_16 &&
      basicTree 42 16 base42_16) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_16 : Prepared 42 16 := Or.inr ⟨base42_16,init42_16⟩
def base42_17 : Nat := baseWord 42 17
theorem init42_17 : initialOK (boxAt 42 17) (cachedGrid 42 17) base42_17 = true ∧
    basicTree 42 17 base42_17 = true := by
  have h : (initialOK (boxAt 42 17) (cachedGrid 42 17) base42_17 &&
      basicTree 42 17 base42_17) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_17 : Prepared 42 17 := Or.inr ⟨base42_17,init42_17⟩
def base42_18 : Nat := baseWord 42 18
theorem init42_18 : initialOK (boxAt 42 18) (cachedGrid 42 18) base42_18 = true ∧
    basicTree 42 18 base42_18 = true := by
  have h : (initialOK (boxAt 42 18) (cachedGrid 42 18) base42_18 &&
      basicTree 42 18 base42_18) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_18 : Prepared 42 18 := Or.inr ⟨base42_18,init42_18⟩
def base42_19 : Nat := baseWord 42 19
theorem init42_19 : initialOK (boxAt 42 19) (cachedGrid 42 19) base42_19 = true ∧
    basicTree 42 19 base42_19 = true := by
  have h : (initialOK (boxAt 42 19) (cachedGrid 42 19) base42_19 &&
      basicTree 42 19 base42_19) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_19 : Prepared 42 19 := Or.inr ⟨base42_19,init42_19⟩
def base42_20 : Nat := baseWord 42 20
theorem init42_20 : initialOK (boxAt 42 20) (cachedGrid 42 20) base42_20 = true ∧
    basicTree 42 20 base42_20 = true := by
  have h : (initialOK (boxAt 42 20) (cachedGrid 42 20) base42_20 &&
      basicTree 42 20 base42_20) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_20 : Prepared 42 20 := Or.inr ⟨base42_20,init42_20⟩
def base42_21 : Nat := baseWord 42 21
theorem init42_21 : initialOK (boxAt 42 21) (cachedGrid 42 21) base42_21 = true ∧
    basicTree 42 21 base42_21 = true := by
  have h : (initialOK (boxAt 42 21) (cachedGrid 42 21) base42_21 &&
      basicTree 42 21 base42_21) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_21 : Prepared 42 21 := Or.inr ⟨base42_21,init42_21⟩
def base42_22 : Nat := baseWord 42 22
theorem init42_22 : initialOK (boxAt 42 22) (cachedGrid 42 22) base42_22 = true ∧
    basicTree 42 22 base42_22 = true := by
  have h : (initialOK (boxAt 42 22) (cachedGrid 42 22) base42_22 &&
      basicTree 42 22 base42_22) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_22 : Prepared 42 22 := Or.inr ⟨base42_22,init42_22⟩
def base42_23 : Nat := baseWord 42 23
theorem init42_23 : initialOK (boxAt 42 23) (cachedGrid 42 23) base42_23 = true ∧
    basicTree 42 23 base42_23 = true := by
  have h : (initialOK (boxAt 42 23) (cachedGrid 42 23) base42_23 &&
      basicTree 42 23 base42_23) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_23 : Prepared 42 23 := Or.inr ⟨base42_23,init42_23⟩
def base42_24 : Nat := baseWord 42 24
theorem init42_24 : initialOK (boxAt 42 24) (cachedGrid 42 24) base42_24 = true ∧
    basicTree 42 24 base42_24 = true := by
  have h : (initialOK (boxAt 42 24) (cachedGrid 42 24) base42_24 &&
      basicTree 42 24 base42_24) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_24 : Prepared 42 24 := Or.inr ⟨base42_24,init42_24⟩
def base42_25 : Nat := baseWord 42 25
theorem init42_25 : initialOK (boxAt 42 25) (cachedGrid 42 25) base42_25 = true ∧
    basicTree 42 25 base42_25 = true := by
  have h : (initialOK (boxAt 42 25) (cachedGrid 42 25) base42_25 &&
      basicTree 42 25 base42_25) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_25 : Prepared 42 25 := Or.inr ⟨base42_25,init42_25⟩
def base42_26 : Nat := baseWord 42 26
theorem init42_26 : initialOK (boxAt 42 26) (cachedGrid 42 26) base42_26 = true ∧
    basicTree 42 26 base42_26 = true := by
  have h : (initialOK (boxAt 42 26) (cachedGrid 42 26) base42_26 &&
      basicTree 42 26 base42_26) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_26 : Prepared 42 26 := Or.inr ⟨base42_26,init42_26⟩
def base42_27 : Nat := baseWord 42 27
theorem init42_27 : initialOK (boxAt 42 27) (cachedGrid 42 27) base42_27 = true ∧
    basicTree 42 27 base42_27 = true := by
  have h : (initialOK (boxAt 42 27) (cachedGrid 42 27) base42_27 &&
      basicTree 42 27 base42_27) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_27 : Prepared 42 27 := Or.inr ⟨base42_27,init42_27⟩
def base42_28 : Nat := baseWord 42 28
theorem init42_28 : initialOK (boxAt 42 28) (cachedGrid 42 28) base42_28 = true ∧
    basicTree 42 28 base42_28 = true := by
  have h : (initialOK (boxAt 42 28) (cachedGrid 42 28) base42_28 &&
      basicTree 42 28 base42_28) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_28 : Prepared 42 28 := Or.inr ⟨base42_28,init42_28⟩
def base42_29 : Nat := baseWord 42 29
theorem init42_29 : initialOK (boxAt 42 29) (cachedGrid 42 29) base42_29 = true ∧
    basicTree 42 29 base42_29 = true := by
  have h : (initialOK (boxAt 42 29) (cachedGrid 42 29) base42_29 &&
      basicTree 42 29 base42_29) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_29 : Prepared 42 29 := Or.inr ⟨base42_29,init42_29⟩
def base42_30 : Nat := baseWord 42 30
theorem init42_30 : initialOK (boxAt 42 30) (cachedGrid 42 30) base42_30 = true ∧
    basicTree 42 30 base42_30 = true := by
  have h : (initialOK (boxAt 42 30) (cachedGrid 42 30) base42_30 &&
      basicTree 42 30 base42_30) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_30 : Prepared 42 30 := Or.inr ⟨base42_30,init42_30⟩
def base42_31 : Nat := baseWord 42 31
theorem init42_31 : initialOK (boxAt 42 31) (cachedGrid 42 31) base42_31 = true ∧
    basicTree 42 31 base42_31 = true := by
  have h : (initialOK (boxAt 42 31) (cachedGrid 42 31) base42_31 &&
      basicTree 42 31 base42_31) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_31 : Prepared 42 31 := Or.inr ⟨base42_31,init42_31⟩

end Stage8Universal.D512
