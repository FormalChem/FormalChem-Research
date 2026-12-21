import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_16 : Nat := baseWord 3 16
theorem init3_16 : initialOK (boxAt 3 16) (cachedGrid 3 16) base3_16 = true ∧
    basicTree 3 16 base3_16 = true := by
  have h : (initialOK (boxAt 3 16) (cachedGrid 3 16) base3_16 &&
      basicTree 3 16 base3_16) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_16 : Prepared 3 16 := Or.inr ⟨base3_16,init3_16⟩
def base3_17 : Nat := baseWord 3 17
theorem init3_17 : initialOK (boxAt 3 17) (cachedGrid 3 17) base3_17 = true ∧
    basicTree 3 17 base3_17 = true := by
  have h : (initialOK (boxAt 3 17) (cachedGrid 3 17) base3_17 &&
      basicTree 3 17 base3_17) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_17 : Prepared 3 17 := Or.inr ⟨base3_17,init3_17⟩
def base3_18 : Nat := baseWord 3 18
theorem init3_18 : initialOK (boxAt 3 18) (cachedGrid 3 18) base3_18 = true ∧
    basicTree 3 18 base3_18 = true := by
  have h : (initialOK (boxAt 3 18) (cachedGrid 3 18) base3_18 &&
      basicTree 3 18 base3_18) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_18 : Prepared 3 18 := Or.inr ⟨base3_18,init3_18⟩
def base3_19 : Nat := baseWord 3 19
theorem init3_19 : initialOK (boxAt 3 19) (cachedGrid 3 19) base3_19 = true ∧
    basicTree 3 19 base3_19 = true := by
  have h : (initialOK (boxAt 3 19) (cachedGrid 3 19) base3_19 &&
      basicTree 3 19 base3_19) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_19 : Prepared 3 19 := Or.inr ⟨base3_19,init3_19⟩
def base3_20 : Nat := baseWord 3 20
theorem init3_20 : initialOK (boxAt 3 20) (cachedGrid 3 20) base3_20 = true ∧
    basicTree 3 20 base3_20 = true := by
  have h : (initialOK (boxAt 3 20) (cachedGrid 3 20) base3_20 &&
      basicTree 3 20 base3_20) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_20 : Prepared 3 20 := Or.inr ⟨base3_20,init3_20⟩
def base3_21 : Nat := baseWord 3 21
theorem init3_21 : initialOK (boxAt 3 21) (cachedGrid 3 21) base3_21 = true ∧
    basicTree 3 21 base3_21 = true := by
  have h : (initialOK (boxAt 3 21) (cachedGrid 3 21) base3_21 &&
      basicTree 3 21 base3_21) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_21 : Prepared 3 21 := Or.inr ⟨base3_21,init3_21⟩
def base3_22 : Nat := baseWord 3 22
theorem init3_22 : initialOK (boxAt 3 22) (cachedGrid 3 22) base3_22 = true ∧
    basicTree 3 22 base3_22 = true := by
  have h : (initialOK (boxAt 3 22) (cachedGrid 3 22) base3_22 &&
      basicTree 3 22 base3_22) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_22 : Prepared 3 22 := Or.inr ⟨base3_22,init3_22⟩
def base3_23 : Nat := baseWord 3 23
theorem init3_23 : initialOK (boxAt 3 23) (cachedGrid 3 23) base3_23 = true ∧
    basicTree 3 23 base3_23 = true := by
  have h : (initialOK (boxAt 3 23) (cachedGrid 3 23) base3_23 &&
      basicTree 3 23 base3_23) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_23 : Prepared 3 23 := Or.inr ⟨base3_23,init3_23⟩
def base3_24 : Nat := baseWord 3 24
theorem init3_24 : initialOK (boxAt 3 24) (cachedGrid 3 24) base3_24 = true ∧
    basicTree 3 24 base3_24 = true := by
  have h : (initialOK (boxAt 3 24) (cachedGrid 3 24) base3_24 &&
      basicTree 3 24 base3_24) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_24 : Prepared 3 24 := Or.inr ⟨base3_24,init3_24⟩
def base3_25 : Nat := baseWord 3 25
theorem init3_25 : initialOK (boxAt 3 25) (cachedGrid 3 25) base3_25 = true ∧
    basicTree 3 25 base3_25 = true := by
  have h : (initialOK (boxAt 3 25) (cachedGrid 3 25) base3_25 &&
      basicTree 3 25 base3_25) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_25 : Prepared 3 25 := Or.inr ⟨base3_25,init3_25⟩
def base3_26 : Nat := baseWord 3 26
theorem init3_26 : initialOK (boxAt 3 26) (cachedGrid 3 26) base3_26 = true ∧
    basicTree 3 26 base3_26 = true := by
  have h : (initialOK (boxAt 3 26) (cachedGrid 3 26) base3_26 &&
      basicTree 3 26 base3_26) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_26 : Prepared 3 26 := Or.inr ⟨base3_26,init3_26⟩
def base3_27 : Nat := baseWord 3 27
theorem init3_27 : initialOK (boxAt 3 27) (cachedGrid 3 27) base3_27 = true ∧
    basicTree 3 27 base3_27 = true := by
  have h : (initialOK (boxAt 3 27) (cachedGrid 3 27) base3_27 &&
      basicTree 3 27 base3_27) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_27 : Prepared 3 27 := Or.inr ⟨base3_27,init3_27⟩
def base3_28 : Nat := baseWord 3 28
theorem init3_28 : initialOK (boxAt 3 28) (cachedGrid 3 28) base3_28 = true ∧
    basicTree 3 28 base3_28 = true := by
  have h : (initialOK (boxAt 3 28) (cachedGrid 3 28) base3_28 &&
      basicTree 3 28 base3_28) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_28 : Prepared 3 28 := Or.inr ⟨base3_28,init3_28⟩
def base3_29 : Nat := baseWord 3 29
theorem init3_29 : initialOK (boxAt 3 29) (cachedGrid 3 29) base3_29 = true ∧
    basicTree 3 29 base3_29 = true := by
  have h : (initialOK (boxAt 3 29) (cachedGrid 3 29) base3_29 &&
      basicTree 3 29 base3_29) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_29 : Prepared 3 29 := Or.inr ⟨base3_29,init3_29⟩
def base3_30 : Nat := baseWord 3 30
theorem init3_30 : initialOK (boxAt 3 30) (cachedGrid 3 30) base3_30 = true ∧
    basicTree 3 30 base3_30 = true := by
  have h : (initialOK (boxAt 3 30) (cachedGrid 3 30) base3_30 &&
      basicTree 3 30 base3_30) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_30 : Prepared 3 30 := Or.inr ⟨base3_30,init3_30⟩
def base3_31 : Nat := baseWord 3 31
theorem init3_31 : initialOK (boxAt 3 31) (cachedGrid 3 31) base3_31 = true ∧
    basicTree 3 31 base3_31 = true := by
  have h : (initialOK (boxAt 3 31) (cachedGrid 3 31) base3_31 &&
      basicTree 3 31 base3_31) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_31 : Prepared 3 31 := Or.inr ⟨base3_31,init3_31⟩

end Stage8Universal.D512
