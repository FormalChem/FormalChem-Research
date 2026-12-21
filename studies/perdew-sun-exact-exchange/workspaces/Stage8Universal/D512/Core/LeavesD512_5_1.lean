import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_16 : Nat := baseWord 5 16
theorem init5_16 : initialOK (boxAt 5 16) (cachedGrid 5 16) base5_16 = true ∧
    basicTree 5 16 base5_16 = true := by
  have h : (initialOK (boxAt 5 16) (cachedGrid 5 16) base5_16 &&
      basicTree 5 16 base5_16) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_16 : Prepared 5 16 := Or.inr ⟨base5_16,init5_16⟩
def base5_17 : Nat := baseWord 5 17
theorem init5_17 : initialOK (boxAt 5 17) (cachedGrid 5 17) base5_17 = true ∧
    basicTree 5 17 base5_17 = true := by
  have h : (initialOK (boxAt 5 17) (cachedGrid 5 17) base5_17 &&
      basicTree 5 17 base5_17) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_17 : Prepared 5 17 := Or.inr ⟨base5_17,init5_17⟩
def base5_18 : Nat := baseWord 5 18
theorem init5_18 : initialOK (boxAt 5 18) (cachedGrid 5 18) base5_18 = true ∧
    basicTree 5 18 base5_18 = true := by
  have h : (initialOK (boxAt 5 18) (cachedGrid 5 18) base5_18 &&
      basicTree 5 18 base5_18) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_18 : Prepared 5 18 := Or.inr ⟨base5_18,init5_18⟩
def base5_19 : Nat := baseWord 5 19
theorem init5_19 : initialOK (boxAt 5 19) (cachedGrid 5 19) base5_19 = true ∧
    basicTree 5 19 base5_19 = true := by
  have h : (initialOK (boxAt 5 19) (cachedGrid 5 19) base5_19 &&
      basicTree 5 19 base5_19) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_19 : Prepared 5 19 := Or.inr ⟨base5_19,init5_19⟩
def base5_20 : Nat := baseWord 5 20
theorem init5_20 : initialOK (boxAt 5 20) (cachedGrid 5 20) base5_20 = true ∧
    basicTree 5 20 base5_20 = true := by
  have h : (initialOK (boxAt 5 20) (cachedGrid 5 20) base5_20 &&
      basicTree 5 20 base5_20) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_20 : Prepared 5 20 := Or.inr ⟨base5_20,init5_20⟩
def base5_21 : Nat := baseWord 5 21
theorem init5_21 : initialOK (boxAt 5 21) (cachedGrid 5 21) base5_21 = true ∧
    basicTree 5 21 base5_21 = true := by
  have h : (initialOK (boxAt 5 21) (cachedGrid 5 21) base5_21 &&
      basicTree 5 21 base5_21) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_21 : Prepared 5 21 := Or.inr ⟨base5_21,init5_21⟩
def base5_22 : Nat := baseWord 5 22
theorem init5_22 : initialOK (boxAt 5 22) (cachedGrid 5 22) base5_22 = true ∧
    basicTree 5 22 base5_22 = true := by
  have h : (initialOK (boxAt 5 22) (cachedGrid 5 22) base5_22 &&
      basicTree 5 22 base5_22) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_22 : Prepared 5 22 := Or.inr ⟨base5_22,init5_22⟩
def base5_23 : Nat := baseWord 5 23
theorem init5_23 : initialOK (boxAt 5 23) (cachedGrid 5 23) base5_23 = true ∧
    basicTree 5 23 base5_23 = true := by
  have h : (initialOK (boxAt 5 23) (cachedGrid 5 23) base5_23 &&
      basicTree 5 23 base5_23) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_23 : Prepared 5 23 := Or.inr ⟨base5_23,init5_23⟩
def base5_24 : Nat := baseWord 5 24
theorem init5_24 : initialOK (boxAt 5 24) (cachedGrid 5 24) base5_24 = true ∧
    basicTree 5 24 base5_24 = true := by
  have h : (initialOK (boxAt 5 24) (cachedGrid 5 24) base5_24 &&
      basicTree 5 24 base5_24) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_24 : Prepared 5 24 := Or.inr ⟨base5_24,init5_24⟩
def base5_25 : Nat := baseWord 5 25
theorem init5_25 : initialOK (boxAt 5 25) (cachedGrid 5 25) base5_25 = true ∧
    basicTree 5 25 base5_25 = true := by
  have h : (initialOK (boxAt 5 25) (cachedGrid 5 25) base5_25 &&
      basicTree 5 25 base5_25) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_25 : Prepared 5 25 := Or.inr ⟨base5_25,init5_25⟩
def base5_26 : Nat := baseWord 5 26
theorem init5_26 : initialOK (boxAt 5 26) (cachedGrid 5 26) base5_26 = true ∧
    basicTree 5 26 base5_26 = true := by
  have h : (initialOK (boxAt 5 26) (cachedGrid 5 26) base5_26 &&
      basicTree 5 26 base5_26) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_26 : Prepared 5 26 := Or.inr ⟨base5_26,init5_26⟩
def base5_27 : Nat := baseWord 5 27
theorem init5_27 : initialOK (boxAt 5 27) (cachedGrid 5 27) base5_27 = true ∧
    basicTree 5 27 base5_27 = true := by
  have h : (initialOK (boxAt 5 27) (cachedGrid 5 27) base5_27 &&
      basicTree 5 27 base5_27) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_27 : Prepared 5 27 := Or.inr ⟨base5_27,init5_27⟩
def base5_28 : Nat := baseWord 5 28
theorem init5_28 : initialOK (boxAt 5 28) (cachedGrid 5 28) base5_28 = true ∧
    basicTree 5 28 base5_28 = true := by
  have h : (initialOK (boxAt 5 28) (cachedGrid 5 28) base5_28 &&
      basicTree 5 28 base5_28) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_28 : Prepared 5 28 := Or.inr ⟨base5_28,init5_28⟩
def base5_29 : Nat := baseWord 5 29
theorem init5_29 : initialOK (boxAt 5 29) (cachedGrid 5 29) base5_29 = true ∧
    basicTree 5 29 base5_29 = true := by
  have h : (initialOK (boxAt 5 29) (cachedGrid 5 29) base5_29 &&
      basicTree 5 29 base5_29) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_29 : Prepared 5 29 := Or.inr ⟨base5_29,init5_29⟩
def base5_30 : Nat := baseWord 5 30
theorem init5_30 : initialOK (boxAt 5 30) (cachedGrid 5 30) base5_30 = true ∧
    basicTree 5 30 base5_30 = true := by
  have h : (initialOK (boxAt 5 30) (cachedGrid 5 30) base5_30 &&
      basicTree 5 30 base5_30) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_30 : Prepared 5 30 := Or.inr ⟨base5_30,init5_30⟩
def base5_31 : Nat := baseWord 5 31
theorem init5_31 : initialOK (boxAt 5 31) (cachedGrid 5 31) base5_31 = true ∧
    basicTree 5 31 base5_31 = true := by
  have h : (initialOK (boxAt 5 31) (cachedGrid 5 31) base5_31 &&
      basicTree 5 31 base5_31) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_31 : Prepared 5 31 := Or.inr ⟨base5_31,init5_31⟩

end Stage8Universal.D512
