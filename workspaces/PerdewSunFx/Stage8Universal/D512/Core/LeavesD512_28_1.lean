import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base28_16 : Nat := baseWord 28 16
theorem init28_16 : initialOK (boxAt 28 16) (cachedGrid 28 16) base28_16 = true ∧
    basicTree 28 16 base28_16 = true := by
  have h : (initialOK (boxAt 28 16) (cachedGrid 28 16) base28_16 &&
      basicTree 28 16 base28_16) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_16 : Prepared 28 16 := Or.inr ⟨base28_16,init28_16⟩
def base28_17 : Nat := baseWord 28 17
theorem init28_17 : initialOK (boxAt 28 17) (cachedGrid 28 17) base28_17 = true ∧
    basicTree 28 17 base28_17 = true := by
  have h : (initialOK (boxAt 28 17) (cachedGrid 28 17) base28_17 &&
      basicTree 28 17 base28_17) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_17 : Prepared 28 17 := Or.inr ⟨base28_17,init28_17⟩
def base28_18 : Nat := baseWord 28 18
theorem init28_18 : initialOK (boxAt 28 18) (cachedGrid 28 18) base28_18 = true ∧
    basicTree 28 18 base28_18 = true := by
  have h : (initialOK (boxAt 28 18) (cachedGrid 28 18) base28_18 &&
      basicTree 28 18 base28_18) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_18 : Prepared 28 18 := Or.inr ⟨base28_18,init28_18⟩
def base28_19 : Nat := baseWord 28 19
theorem init28_19 : initialOK (boxAt 28 19) (cachedGrid 28 19) base28_19 = true ∧
    basicTree 28 19 base28_19 = true := by
  have h : (initialOK (boxAt 28 19) (cachedGrid 28 19) base28_19 &&
      basicTree 28 19 base28_19) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_19 : Prepared 28 19 := Or.inr ⟨base28_19,init28_19⟩
def base28_20 : Nat := baseWord 28 20
theorem init28_20 : initialOK (boxAt 28 20) (cachedGrid 28 20) base28_20 = true ∧
    basicTree 28 20 base28_20 = true := by
  have h : (initialOK (boxAt 28 20) (cachedGrid 28 20) base28_20 &&
      basicTree 28 20 base28_20) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_20 : Prepared 28 20 := Or.inr ⟨base28_20,init28_20⟩
def base28_21 : Nat := baseWord 28 21
theorem init28_21 : initialOK (boxAt 28 21) (cachedGrid 28 21) base28_21 = true ∧
    basicTree 28 21 base28_21 = true := by
  have h : (initialOK (boxAt 28 21) (cachedGrid 28 21) base28_21 &&
      basicTree 28 21 base28_21) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_21 : Prepared 28 21 := Or.inr ⟨base28_21,init28_21⟩
def base28_22 : Nat := baseWord 28 22
theorem init28_22 : initialOK (boxAt 28 22) (cachedGrid 28 22) base28_22 = true ∧
    basicTree 28 22 base28_22 = true := by
  have h : (initialOK (boxAt 28 22) (cachedGrid 28 22) base28_22 &&
      basicTree 28 22 base28_22) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_22 : Prepared 28 22 := Or.inr ⟨base28_22,init28_22⟩
def base28_23 : Nat := baseWord 28 23
theorem init28_23 : initialOK (boxAt 28 23) (cachedGrid 28 23) base28_23 = true ∧
    basicTree 28 23 base28_23 = true := by
  have h : (initialOK (boxAt 28 23) (cachedGrid 28 23) base28_23 &&
      basicTree 28 23 base28_23) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_23 : Prepared 28 23 := Or.inr ⟨base28_23,init28_23⟩
def base28_24 : Nat := baseWord 28 24
theorem init28_24 : initialOK (boxAt 28 24) (cachedGrid 28 24) base28_24 = true ∧
    basicTree 28 24 base28_24 = true := by
  have h : (initialOK (boxAt 28 24) (cachedGrid 28 24) base28_24 &&
      basicTree 28 24 base28_24) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_24 : Prepared 28 24 := Or.inr ⟨base28_24,init28_24⟩
def base28_25 : Nat := baseWord 28 25
theorem init28_25 : initialOK (boxAt 28 25) (cachedGrid 28 25) base28_25 = true ∧
    basicTree 28 25 base28_25 = true := by
  have h : (initialOK (boxAt 28 25) (cachedGrid 28 25) base28_25 &&
      basicTree 28 25 base28_25) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_25 : Prepared 28 25 := Or.inr ⟨base28_25,init28_25⟩
def base28_26 : Nat := baseWord 28 26
theorem init28_26 : initialOK (boxAt 28 26) (cachedGrid 28 26) base28_26 = true ∧
    basicTree 28 26 base28_26 = true := by
  have h : (initialOK (boxAt 28 26) (cachedGrid 28 26) base28_26 &&
      basicTree 28 26 base28_26) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_26 : Prepared 28 26 := Or.inr ⟨base28_26,init28_26⟩
def base28_27 : Nat := baseWord 28 27
theorem init28_27 : initialOK (boxAt 28 27) (cachedGrid 28 27) base28_27 = true ∧
    basicTree 28 27 base28_27 = true := by
  have h : (initialOK (boxAt 28 27) (cachedGrid 28 27) base28_27 &&
      basicTree 28 27 base28_27) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_27 : Prepared 28 27 := Or.inr ⟨base28_27,init28_27⟩
def base28_28 : Nat := baseWord 28 28
theorem init28_28 : initialOK (boxAt 28 28) (cachedGrid 28 28) base28_28 = true ∧
    basicTree 28 28 base28_28 = true := by
  have h : (initialOK (boxAt 28 28) (cachedGrid 28 28) base28_28 &&
      basicTree 28 28 base28_28) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_28 : Prepared 28 28 := Or.inr ⟨base28_28,init28_28⟩
def base28_29 : Nat := baseWord 28 29
theorem init28_29 : initialOK (boxAt 28 29) (cachedGrid 28 29) base28_29 = true ∧
    basicTree 28 29 base28_29 = true := by
  have h : (initialOK (boxAt 28 29) (cachedGrid 28 29) base28_29 &&
      basicTree 28 29 base28_29) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_29 : Prepared 28 29 := Or.inr ⟨base28_29,init28_29⟩
def base28_30 : Nat := baseWord 28 30
theorem init28_30 : initialOK (boxAt 28 30) (cachedGrid 28 30) base28_30 = true ∧
    basicTree 28 30 base28_30 = true := by
  have h : (initialOK (boxAt 28 30) (cachedGrid 28 30) base28_30 &&
      basicTree 28 30 base28_30) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_30 : Prepared 28 30 := Or.inr ⟨base28_30,init28_30⟩
def base28_31 : Nat := baseWord 28 31
theorem init28_31 : initialOK (boxAt 28 31) (cachedGrid 28 31) base28_31 = true ∧
    basicTree 28 31 base28_31 = true := by
  have h : (initialOK (boxAt 28 31) (cachedGrid 28 31) base28_31 &&
      basicTree 28 31 base28_31) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_31 : Prepared 28 31 := Or.inr ⟨base28_31,init28_31⟩

end Stage8Universal.D512
