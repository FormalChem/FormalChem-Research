import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_16 : Nat := baseWord 17 16
theorem init17_16 : initialOK (boxAt 17 16) (cachedGrid 17 16) base17_16 = true ∧
    basicTree 17 16 base17_16 = true := by
  have h : (initialOK (boxAt 17 16) (cachedGrid 17 16) base17_16 &&
      basicTree 17 16 base17_16) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_16 : Prepared 17 16 := Or.inr ⟨base17_16,init17_16⟩
def base17_17 : Nat := baseWord 17 17
theorem init17_17 : initialOK (boxAt 17 17) (cachedGrid 17 17) base17_17 = true ∧
    basicTree 17 17 base17_17 = true := by
  have h : (initialOK (boxAt 17 17) (cachedGrid 17 17) base17_17 &&
      basicTree 17 17 base17_17) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_17 : Prepared 17 17 := Or.inr ⟨base17_17,init17_17⟩
def base17_18 : Nat := baseWord 17 18
theorem init17_18 : initialOK (boxAt 17 18) (cachedGrid 17 18) base17_18 = true ∧
    basicTree 17 18 base17_18 = true := by
  have h : (initialOK (boxAt 17 18) (cachedGrid 17 18) base17_18 &&
      basicTree 17 18 base17_18) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_18 : Prepared 17 18 := Or.inr ⟨base17_18,init17_18⟩
def base17_19 : Nat := baseWord 17 19
theorem init17_19 : initialOK (boxAt 17 19) (cachedGrid 17 19) base17_19 = true ∧
    basicTree 17 19 base17_19 = true := by
  have h : (initialOK (boxAt 17 19) (cachedGrid 17 19) base17_19 &&
      basicTree 17 19 base17_19) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_19 : Prepared 17 19 := Or.inr ⟨base17_19,init17_19⟩
def base17_20 : Nat := baseWord 17 20
theorem init17_20 : initialOK (boxAt 17 20) (cachedGrid 17 20) base17_20 = true ∧
    basicTree 17 20 base17_20 = true := by
  have h : (initialOK (boxAt 17 20) (cachedGrid 17 20) base17_20 &&
      basicTree 17 20 base17_20) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_20 : Prepared 17 20 := Or.inr ⟨base17_20,init17_20⟩
def base17_21 : Nat := baseWord 17 21
theorem init17_21 : initialOK (boxAt 17 21) (cachedGrid 17 21) base17_21 = true ∧
    basicTree 17 21 base17_21 = true := by
  have h : (initialOK (boxAt 17 21) (cachedGrid 17 21) base17_21 &&
      basicTree 17 21 base17_21) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_21 : Prepared 17 21 := Or.inr ⟨base17_21,init17_21⟩
def base17_22 : Nat := baseWord 17 22
theorem init17_22 : initialOK (boxAt 17 22) (cachedGrid 17 22) base17_22 = true ∧
    basicTree 17 22 base17_22 = true := by
  have h : (initialOK (boxAt 17 22) (cachedGrid 17 22) base17_22 &&
      basicTree 17 22 base17_22) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_22 : Prepared 17 22 := Or.inr ⟨base17_22,init17_22⟩
def base17_23 : Nat := baseWord 17 23
theorem init17_23 : initialOK (boxAt 17 23) (cachedGrid 17 23) base17_23 = true ∧
    basicTree 17 23 base17_23 = true := by
  have h : (initialOK (boxAt 17 23) (cachedGrid 17 23) base17_23 &&
      basicTree 17 23 base17_23) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_23 : Prepared 17 23 := Or.inr ⟨base17_23,init17_23⟩
def base17_24 : Nat := baseWord 17 24
theorem init17_24 : initialOK (boxAt 17 24) (cachedGrid 17 24) base17_24 = true ∧
    basicTree 17 24 base17_24 = true := by
  have h : (initialOK (boxAt 17 24) (cachedGrid 17 24) base17_24 &&
      basicTree 17 24 base17_24) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_24 : Prepared 17 24 := Or.inr ⟨base17_24,init17_24⟩
def base17_25 : Nat := baseWord 17 25
theorem init17_25 : initialOK (boxAt 17 25) (cachedGrid 17 25) base17_25 = true ∧
    basicTree 17 25 base17_25 = true := by
  have h : (initialOK (boxAt 17 25) (cachedGrid 17 25) base17_25 &&
      basicTree 17 25 base17_25) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_25 : Prepared 17 25 := Or.inr ⟨base17_25,init17_25⟩
def base17_26 : Nat := baseWord 17 26
theorem init17_26 : initialOK (boxAt 17 26) (cachedGrid 17 26) base17_26 = true ∧
    basicTree 17 26 base17_26 = true := by
  have h : (initialOK (boxAt 17 26) (cachedGrid 17 26) base17_26 &&
      basicTree 17 26 base17_26) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_26 : Prepared 17 26 := Or.inr ⟨base17_26,init17_26⟩
def base17_27 : Nat := baseWord 17 27
theorem init17_27 : initialOK (boxAt 17 27) (cachedGrid 17 27) base17_27 = true ∧
    basicTree 17 27 base17_27 = true := by
  have h : (initialOK (boxAt 17 27) (cachedGrid 17 27) base17_27 &&
      basicTree 17 27 base17_27) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_27 : Prepared 17 27 := Or.inr ⟨base17_27,init17_27⟩
def base17_28 : Nat := baseWord 17 28
theorem init17_28 : initialOK (boxAt 17 28) (cachedGrid 17 28) base17_28 = true ∧
    basicTree 17 28 base17_28 = true := by
  have h : (initialOK (boxAt 17 28) (cachedGrid 17 28) base17_28 &&
      basicTree 17 28 base17_28) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_28 : Prepared 17 28 := Or.inr ⟨base17_28,init17_28⟩
def base17_29 : Nat := baseWord 17 29
theorem init17_29 : initialOK (boxAt 17 29) (cachedGrid 17 29) base17_29 = true ∧
    basicTree 17 29 base17_29 = true := by
  have h : (initialOK (boxAt 17 29) (cachedGrid 17 29) base17_29 &&
      basicTree 17 29 base17_29) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_29 : Prepared 17 29 := Or.inr ⟨base17_29,init17_29⟩
def base17_30 : Nat := baseWord 17 30
theorem init17_30 : initialOK (boxAt 17 30) (cachedGrid 17 30) base17_30 = true ∧
    basicTree 17 30 base17_30 = true := by
  have h : (initialOK (boxAt 17 30) (cachedGrid 17 30) base17_30 &&
      basicTree 17 30 base17_30) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_30 : Prepared 17 30 := Or.inr ⟨base17_30,init17_30⟩
def base17_31 : Nat := baseWord 17 31
theorem init17_31 : initialOK (boxAt 17 31) (cachedGrid 17 31) base17_31 = true ∧
    basicTree 17 31 base17_31 = true := by
  have h : (initialOK (boxAt 17 31) (cachedGrid 17 31) base17_31 &&
      basicTree 17 31 base17_31) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_31 : Prepared 17 31 := Or.inr ⟨base17_31,init17_31⟩

end Stage8Universal.D512
