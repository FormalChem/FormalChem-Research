import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base39_16 : Nat := baseWord 39 16
theorem init39_16 : initialOK (boxAt 39 16) (cachedGrid 39 16) base39_16 = true ∧
    basicTree 39 16 base39_16 = true := by
  have h : (initialOK (boxAt 39 16) (cachedGrid 39 16) base39_16 &&
      basicTree 39 16 base39_16) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_16 : Prepared 39 16 := Or.inr ⟨base39_16,init39_16⟩
def base39_17 : Nat := baseWord 39 17
theorem init39_17 : initialOK (boxAt 39 17) (cachedGrid 39 17) base39_17 = true ∧
    basicTree 39 17 base39_17 = true := by
  have h : (initialOK (boxAt 39 17) (cachedGrid 39 17) base39_17 &&
      basicTree 39 17 base39_17) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_17 : Prepared 39 17 := Or.inr ⟨base39_17,init39_17⟩
def base39_18 : Nat := baseWord 39 18
theorem init39_18 : initialOK (boxAt 39 18) (cachedGrid 39 18) base39_18 = true ∧
    basicTree 39 18 base39_18 = true := by
  have h : (initialOK (boxAt 39 18) (cachedGrid 39 18) base39_18 &&
      basicTree 39 18 base39_18) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_18 : Prepared 39 18 := Or.inr ⟨base39_18,init39_18⟩
def base39_19 : Nat := baseWord 39 19
theorem init39_19 : initialOK (boxAt 39 19) (cachedGrid 39 19) base39_19 = true ∧
    basicTree 39 19 base39_19 = true := by
  have h : (initialOK (boxAt 39 19) (cachedGrid 39 19) base39_19 &&
      basicTree 39 19 base39_19) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_19 : Prepared 39 19 := Or.inr ⟨base39_19,init39_19⟩
def base39_20 : Nat := baseWord 39 20
theorem init39_20 : initialOK (boxAt 39 20) (cachedGrid 39 20) base39_20 = true ∧
    basicTree 39 20 base39_20 = true := by
  have h : (initialOK (boxAt 39 20) (cachedGrid 39 20) base39_20 &&
      basicTree 39 20 base39_20) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_20 : Prepared 39 20 := Or.inr ⟨base39_20,init39_20⟩
def base39_21 : Nat := baseWord 39 21
theorem init39_21 : initialOK (boxAt 39 21) (cachedGrid 39 21) base39_21 = true ∧
    basicTree 39 21 base39_21 = true := by
  have h : (initialOK (boxAt 39 21) (cachedGrid 39 21) base39_21 &&
      basicTree 39 21 base39_21) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_21 : Prepared 39 21 := Or.inr ⟨base39_21,init39_21⟩
def base39_22 : Nat := baseWord 39 22
theorem init39_22 : initialOK (boxAt 39 22) (cachedGrid 39 22) base39_22 = true ∧
    basicTree 39 22 base39_22 = true := by
  have h : (initialOK (boxAt 39 22) (cachedGrid 39 22) base39_22 &&
      basicTree 39 22 base39_22) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_22 : Prepared 39 22 := Or.inr ⟨base39_22,init39_22⟩
def base39_23 : Nat := baseWord 39 23
theorem init39_23 : initialOK (boxAt 39 23) (cachedGrid 39 23) base39_23 = true ∧
    basicTree 39 23 base39_23 = true := by
  have h : (initialOK (boxAt 39 23) (cachedGrid 39 23) base39_23 &&
      basicTree 39 23 base39_23) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_23 : Prepared 39 23 := Or.inr ⟨base39_23,init39_23⟩
def base39_24 : Nat := baseWord 39 24
theorem init39_24 : initialOK (boxAt 39 24) (cachedGrid 39 24) base39_24 = true ∧
    basicTree 39 24 base39_24 = true := by
  have h : (initialOK (boxAt 39 24) (cachedGrid 39 24) base39_24 &&
      basicTree 39 24 base39_24) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_24 : Prepared 39 24 := Or.inr ⟨base39_24,init39_24⟩
def base39_25 : Nat := baseWord 39 25
theorem init39_25 : initialOK (boxAt 39 25) (cachedGrid 39 25) base39_25 = true ∧
    basicTree 39 25 base39_25 = true := by
  have h : (initialOK (boxAt 39 25) (cachedGrid 39 25) base39_25 &&
      basicTree 39 25 base39_25) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_25 : Prepared 39 25 := Or.inr ⟨base39_25,init39_25⟩
def base39_26 : Nat := baseWord 39 26
theorem init39_26 : initialOK (boxAt 39 26) (cachedGrid 39 26) base39_26 = true ∧
    basicTree 39 26 base39_26 = true := by
  have h : (initialOK (boxAt 39 26) (cachedGrid 39 26) base39_26 &&
      basicTree 39 26 base39_26) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_26 : Prepared 39 26 := Or.inr ⟨base39_26,init39_26⟩
def base39_27 : Nat := baseWord 39 27
theorem init39_27 : initialOK (boxAt 39 27) (cachedGrid 39 27) base39_27 = true ∧
    basicTree 39 27 base39_27 = true := by
  have h : (initialOK (boxAt 39 27) (cachedGrid 39 27) base39_27 &&
      basicTree 39 27 base39_27) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_27 : Prepared 39 27 := Or.inr ⟨base39_27,init39_27⟩
def base39_28 : Nat := baseWord 39 28
theorem init39_28 : initialOK (boxAt 39 28) (cachedGrid 39 28) base39_28 = true ∧
    basicTree 39 28 base39_28 = true := by
  have h : (initialOK (boxAt 39 28) (cachedGrid 39 28) base39_28 &&
      basicTree 39 28 base39_28) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_28 : Prepared 39 28 := Or.inr ⟨base39_28,init39_28⟩
def base39_29 : Nat := baseWord 39 29
theorem init39_29 : initialOK (boxAt 39 29) (cachedGrid 39 29) base39_29 = true ∧
    basicTree 39 29 base39_29 = true := by
  have h : (initialOK (boxAt 39 29) (cachedGrid 39 29) base39_29 &&
      basicTree 39 29 base39_29) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_29 : Prepared 39 29 := Or.inr ⟨base39_29,init39_29⟩
def base39_30 : Nat := baseWord 39 30
theorem init39_30 : initialOK (boxAt 39 30) (cachedGrid 39 30) base39_30 = true ∧
    basicTree 39 30 base39_30 = true := by
  have h : (initialOK (boxAt 39 30) (cachedGrid 39 30) base39_30 &&
      basicTree 39 30 base39_30) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_30 : Prepared 39 30 := Or.inr ⟨base39_30,init39_30⟩
def base39_31 : Nat := baseWord 39 31
theorem init39_31 : initialOK (boxAt 39 31) (cachedGrid 39 31) base39_31 = true ∧
    basicTree 39 31 base39_31 = true := by
  have h : (initialOK (boxAt 39 31) (cachedGrid 39 31) base39_31 &&
      basicTree 39 31 base39_31) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_31 : Prepared 39 31 := Or.inr ⟨base39_31,init39_31⟩

end Stage8Universal.D512
