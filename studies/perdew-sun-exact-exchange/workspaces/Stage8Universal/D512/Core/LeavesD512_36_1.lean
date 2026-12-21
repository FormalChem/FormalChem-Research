import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base36_16 : Nat := baseWord 36 16
theorem init36_16 : initialOK (boxAt 36 16) (cachedGrid 36 16) base36_16 = true ∧
    basicTree 36 16 base36_16 = true := by
  have h : (initialOK (boxAt 36 16) (cachedGrid 36 16) base36_16 &&
      basicTree 36 16 base36_16) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_16 : Prepared 36 16 := Or.inr ⟨base36_16,init36_16⟩
def base36_17 : Nat := baseWord 36 17
theorem init36_17 : initialOK (boxAt 36 17) (cachedGrid 36 17) base36_17 = true ∧
    basicTree 36 17 base36_17 = true := by
  have h : (initialOK (boxAt 36 17) (cachedGrid 36 17) base36_17 &&
      basicTree 36 17 base36_17) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_17 : Prepared 36 17 := Or.inr ⟨base36_17,init36_17⟩
def base36_18 : Nat := baseWord 36 18
theorem init36_18 : initialOK (boxAt 36 18) (cachedGrid 36 18) base36_18 = true ∧
    basicTree 36 18 base36_18 = true := by
  have h : (initialOK (boxAt 36 18) (cachedGrid 36 18) base36_18 &&
      basicTree 36 18 base36_18) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_18 : Prepared 36 18 := Or.inr ⟨base36_18,init36_18⟩
def base36_19 : Nat := baseWord 36 19
theorem init36_19 : initialOK (boxAt 36 19) (cachedGrid 36 19) base36_19 = true ∧
    basicTree 36 19 base36_19 = true := by
  have h : (initialOK (boxAt 36 19) (cachedGrid 36 19) base36_19 &&
      basicTree 36 19 base36_19) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_19 : Prepared 36 19 := Or.inr ⟨base36_19,init36_19⟩
def base36_20 : Nat := baseWord 36 20
theorem init36_20 : initialOK (boxAt 36 20) (cachedGrid 36 20) base36_20 = true ∧
    basicTree 36 20 base36_20 = true := by
  have h : (initialOK (boxAt 36 20) (cachedGrid 36 20) base36_20 &&
      basicTree 36 20 base36_20) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_20 : Prepared 36 20 := Or.inr ⟨base36_20,init36_20⟩
def base36_21 : Nat := baseWord 36 21
theorem init36_21 : initialOK (boxAt 36 21) (cachedGrid 36 21) base36_21 = true ∧
    basicTree 36 21 base36_21 = true := by
  have h : (initialOK (boxAt 36 21) (cachedGrid 36 21) base36_21 &&
      basicTree 36 21 base36_21) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_21 : Prepared 36 21 := Or.inr ⟨base36_21,init36_21⟩
def base36_22 : Nat := baseWord 36 22
theorem init36_22 : initialOK (boxAt 36 22) (cachedGrid 36 22) base36_22 = true ∧
    basicTree 36 22 base36_22 = true := by
  have h : (initialOK (boxAt 36 22) (cachedGrid 36 22) base36_22 &&
      basicTree 36 22 base36_22) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_22 : Prepared 36 22 := Or.inr ⟨base36_22,init36_22⟩
def base36_23 : Nat := baseWord 36 23
theorem init36_23 : initialOK (boxAt 36 23) (cachedGrid 36 23) base36_23 = true ∧
    basicTree 36 23 base36_23 = true := by
  have h : (initialOK (boxAt 36 23) (cachedGrid 36 23) base36_23 &&
      basicTree 36 23 base36_23) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_23 : Prepared 36 23 := Or.inr ⟨base36_23,init36_23⟩
def base36_24 : Nat := baseWord 36 24
theorem init36_24 : initialOK (boxAt 36 24) (cachedGrid 36 24) base36_24 = true ∧
    basicTree 36 24 base36_24 = true := by
  have h : (initialOK (boxAt 36 24) (cachedGrid 36 24) base36_24 &&
      basicTree 36 24 base36_24) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_24 : Prepared 36 24 := Or.inr ⟨base36_24,init36_24⟩
def base36_25 : Nat := baseWord 36 25
theorem init36_25 : initialOK (boxAt 36 25) (cachedGrid 36 25) base36_25 = true ∧
    basicTree 36 25 base36_25 = true := by
  have h : (initialOK (boxAt 36 25) (cachedGrid 36 25) base36_25 &&
      basicTree 36 25 base36_25) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_25 : Prepared 36 25 := Or.inr ⟨base36_25,init36_25⟩
def base36_26 : Nat := baseWord 36 26
theorem init36_26 : initialOK (boxAt 36 26) (cachedGrid 36 26) base36_26 = true ∧
    basicTree 36 26 base36_26 = true := by
  have h : (initialOK (boxAt 36 26) (cachedGrid 36 26) base36_26 &&
      basicTree 36 26 base36_26) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_26 : Prepared 36 26 := Or.inr ⟨base36_26,init36_26⟩
def base36_27 : Nat := baseWord 36 27
theorem init36_27 : initialOK (boxAt 36 27) (cachedGrid 36 27) base36_27 = true ∧
    basicTree 36 27 base36_27 = true := by
  have h : (initialOK (boxAt 36 27) (cachedGrid 36 27) base36_27 &&
      basicTree 36 27 base36_27) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_27 : Prepared 36 27 := Or.inr ⟨base36_27,init36_27⟩
def base36_28 : Nat := baseWord 36 28
theorem init36_28 : initialOK (boxAt 36 28) (cachedGrid 36 28) base36_28 = true ∧
    basicTree 36 28 base36_28 = true := by
  have h : (initialOK (boxAt 36 28) (cachedGrid 36 28) base36_28 &&
      basicTree 36 28 base36_28) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_28 : Prepared 36 28 := Or.inr ⟨base36_28,init36_28⟩
def base36_29 : Nat := baseWord 36 29
theorem init36_29 : initialOK (boxAt 36 29) (cachedGrid 36 29) base36_29 = true ∧
    basicTree 36 29 base36_29 = true := by
  have h : (initialOK (boxAt 36 29) (cachedGrid 36 29) base36_29 &&
      basicTree 36 29 base36_29) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_29 : Prepared 36 29 := Or.inr ⟨base36_29,init36_29⟩
def base36_30 : Nat := baseWord 36 30
theorem init36_30 : initialOK (boxAt 36 30) (cachedGrid 36 30) base36_30 = true ∧
    basicTree 36 30 base36_30 = true := by
  have h : (initialOK (boxAt 36 30) (cachedGrid 36 30) base36_30 &&
      basicTree 36 30 base36_30) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_30 : Prepared 36 30 := Or.inr ⟨base36_30,init36_30⟩
def base36_31 : Nat := baseWord 36 31
theorem init36_31 : initialOK (boxAt 36 31) (cachedGrid 36 31) base36_31 = true ∧
    basicTree 36 31 base36_31 = true := by
  have h : (initialOK (boxAt 36 31) (cachedGrid 36 31) base36_31 &&
      basicTree 36 31 base36_31) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_31 : Prepared 36 31 := Or.inr ⟨base36_31,init36_31⟩

end Stage8Universal.D512
