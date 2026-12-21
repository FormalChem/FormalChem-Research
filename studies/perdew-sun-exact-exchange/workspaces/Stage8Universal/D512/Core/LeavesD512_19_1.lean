import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base19_16 : Nat := baseWord 19 16
theorem init19_16 : initialOK (boxAt 19 16) (cachedGrid 19 16) base19_16 = true ∧
    basicTree 19 16 base19_16 = true := by
  have h : (initialOK (boxAt 19 16) (cachedGrid 19 16) base19_16 &&
      basicTree 19 16 base19_16) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_16 : Prepared 19 16 := Or.inr ⟨base19_16,init19_16⟩
def base19_17 : Nat := baseWord 19 17
theorem init19_17 : initialOK (boxAt 19 17) (cachedGrid 19 17) base19_17 = true ∧
    basicTree 19 17 base19_17 = true := by
  have h : (initialOK (boxAt 19 17) (cachedGrid 19 17) base19_17 &&
      basicTree 19 17 base19_17) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_17 : Prepared 19 17 := Or.inr ⟨base19_17,init19_17⟩
def base19_18 : Nat := baseWord 19 18
theorem init19_18 : initialOK (boxAt 19 18) (cachedGrid 19 18) base19_18 = true ∧
    basicTree 19 18 base19_18 = true := by
  have h : (initialOK (boxAt 19 18) (cachedGrid 19 18) base19_18 &&
      basicTree 19 18 base19_18) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_18 : Prepared 19 18 := Or.inr ⟨base19_18,init19_18⟩
def base19_19 : Nat := baseWord 19 19
theorem init19_19 : initialOK (boxAt 19 19) (cachedGrid 19 19) base19_19 = true ∧
    basicTree 19 19 base19_19 = true := by
  have h : (initialOK (boxAt 19 19) (cachedGrid 19 19) base19_19 &&
      basicTree 19 19 base19_19) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_19 : Prepared 19 19 := Or.inr ⟨base19_19,init19_19⟩
def base19_20 : Nat := baseWord 19 20
theorem init19_20 : initialOK (boxAt 19 20) (cachedGrid 19 20) base19_20 = true ∧
    basicTree 19 20 base19_20 = true := by
  have h : (initialOK (boxAt 19 20) (cachedGrid 19 20) base19_20 &&
      basicTree 19 20 base19_20) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_20 : Prepared 19 20 := Or.inr ⟨base19_20,init19_20⟩
def base19_21 : Nat := baseWord 19 21
theorem init19_21 : initialOK (boxAt 19 21) (cachedGrid 19 21) base19_21 = true ∧
    basicTree 19 21 base19_21 = true := by
  have h : (initialOK (boxAt 19 21) (cachedGrid 19 21) base19_21 &&
      basicTree 19 21 base19_21) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_21 : Prepared 19 21 := Or.inr ⟨base19_21,init19_21⟩
def base19_22 : Nat := baseWord 19 22
theorem init19_22 : initialOK (boxAt 19 22) (cachedGrid 19 22) base19_22 = true ∧
    basicTree 19 22 base19_22 = true := by
  have h : (initialOK (boxAt 19 22) (cachedGrid 19 22) base19_22 &&
      basicTree 19 22 base19_22) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_22 : Prepared 19 22 := Or.inr ⟨base19_22,init19_22⟩
def base19_23 : Nat := baseWord 19 23
theorem init19_23 : initialOK (boxAt 19 23) (cachedGrid 19 23) base19_23 = true ∧
    basicTree 19 23 base19_23 = true := by
  have h : (initialOK (boxAt 19 23) (cachedGrid 19 23) base19_23 &&
      basicTree 19 23 base19_23) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_23 : Prepared 19 23 := Or.inr ⟨base19_23,init19_23⟩
def base19_24 : Nat := baseWord 19 24
theorem init19_24 : initialOK (boxAt 19 24) (cachedGrid 19 24) base19_24 = true ∧
    basicTree 19 24 base19_24 = true := by
  have h : (initialOK (boxAt 19 24) (cachedGrid 19 24) base19_24 &&
      basicTree 19 24 base19_24) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_24 : Prepared 19 24 := Or.inr ⟨base19_24,init19_24⟩
def base19_25 : Nat := baseWord 19 25
theorem init19_25 : initialOK (boxAt 19 25) (cachedGrid 19 25) base19_25 = true ∧
    basicTree 19 25 base19_25 = true := by
  have h : (initialOK (boxAt 19 25) (cachedGrid 19 25) base19_25 &&
      basicTree 19 25 base19_25) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_25 : Prepared 19 25 := Or.inr ⟨base19_25,init19_25⟩
def base19_26 : Nat := baseWord 19 26
theorem init19_26 : initialOK (boxAt 19 26) (cachedGrid 19 26) base19_26 = true ∧
    basicTree 19 26 base19_26 = true := by
  have h : (initialOK (boxAt 19 26) (cachedGrid 19 26) base19_26 &&
      basicTree 19 26 base19_26) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_26 : Prepared 19 26 := Or.inr ⟨base19_26,init19_26⟩
def base19_27 : Nat := baseWord 19 27
theorem init19_27 : initialOK (boxAt 19 27) (cachedGrid 19 27) base19_27 = true ∧
    basicTree 19 27 base19_27 = true := by
  have h : (initialOK (boxAt 19 27) (cachedGrid 19 27) base19_27 &&
      basicTree 19 27 base19_27) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_27 : Prepared 19 27 := Or.inr ⟨base19_27,init19_27⟩
def base19_28 : Nat := baseWord 19 28
theorem init19_28 : initialOK (boxAt 19 28) (cachedGrid 19 28) base19_28 = true ∧
    basicTree 19 28 base19_28 = true := by
  have h : (initialOK (boxAt 19 28) (cachedGrid 19 28) base19_28 &&
      basicTree 19 28 base19_28) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_28 : Prepared 19 28 := Or.inr ⟨base19_28,init19_28⟩
def base19_29 : Nat := baseWord 19 29
theorem init19_29 : initialOK (boxAt 19 29) (cachedGrid 19 29) base19_29 = true ∧
    basicTree 19 29 base19_29 = true := by
  have h : (initialOK (boxAt 19 29) (cachedGrid 19 29) base19_29 &&
      basicTree 19 29 base19_29) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_29 : Prepared 19 29 := Or.inr ⟨base19_29,init19_29⟩
def base19_30 : Nat := baseWord 19 30
theorem init19_30 : initialOK (boxAt 19 30) (cachedGrid 19 30) base19_30 = true ∧
    basicTree 19 30 base19_30 = true := by
  have h : (initialOK (boxAt 19 30) (cachedGrid 19 30) base19_30 &&
      basicTree 19 30 base19_30) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_30 : Prepared 19 30 := Or.inr ⟨base19_30,init19_30⟩
def base19_31 : Nat := baseWord 19 31
theorem init19_31 : initialOK (boxAt 19 31) (cachedGrid 19 31) base19_31 = true ∧
    basicTree 19 31 base19_31 = true := by
  have h : (initialOK (boxAt 19 31) (cachedGrid 19 31) base19_31 &&
      basicTree 19 31 base19_31) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_31 : Prepared 19 31 := Or.inr ⟨base19_31,init19_31⟩

end Stage8Universal.D512
