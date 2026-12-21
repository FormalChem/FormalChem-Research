import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base40_16 : Nat := baseWord 40 16
theorem init40_16 : initialOK (boxAt 40 16) (cachedGrid 40 16) base40_16 = true ∧
    basicTree 40 16 base40_16 = true := by
  have h : (initialOK (boxAt 40 16) (cachedGrid 40 16) base40_16 &&
      basicTree 40 16 base40_16) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_16 : Prepared 40 16 := Or.inr ⟨base40_16,init40_16⟩
def base40_17 : Nat := baseWord 40 17
theorem init40_17 : initialOK (boxAt 40 17) (cachedGrid 40 17) base40_17 = true ∧
    basicTree 40 17 base40_17 = true := by
  have h : (initialOK (boxAt 40 17) (cachedGrid 40 17) base40_17 &&
      basicTree 40 17 base40_17) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_17 : Prepared 40 17 := Or.inr ⟨base40_17,init40_17⟩
def base40_18 : Nat := baseWord 40 18
theorem init40_18 : initialOK (boxAt 40 18) (cachedGrid 40 18) base40_18 = true ∧
    basicTree 40 18 base40_18 = true := by
  have h : (initialOK (boxAt 40 18) (cachedGrid 40 18) base40_18 &&
      basicTree 40 18 base40_18) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_18 : Prepared 40 18 := Or.inr ⟨base40_18,init40_18⟩
def base40_19 : Nat := baseWord 40 19
theorem init40_19 : initialOK (boxAt 40 19) (cachedGrid 40 19) base40_19 = true ∧
    basicTree 40 19 base40_19 = true := by
  have h : (initialOK (boxAt 40 19) (cachedGrid 40 19) base40_19 &&
      basicTree 40 19 base40_19) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_19 : Prepared 40 19 := Or.inr ⟨base40_19,init40_19⟩
def base40_20 : Nat := baseWord 40 20
theorem init40_20 : initialOK (boxAt 40 20) (cachedGrid 40 20) base40_20 = true ∧
    basicTree 40 20 base40_20 = true := by
  have h : (initialOK (boxAt 40 20) (cachedGrid 40 20) base40_20 &&
      basicTree 40 20 base40_20) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_20 : Prepared 40 20 := Or.inr ⟨base40_20,init40_20⟩
def base40_21 : Nat := baseWord 40 21
theorem init40_21 : initialOK (boxAt 40 21) (cachedGrid 40 21) base40_21 = true ∧
    basicTree 40 21 base40_21 = true := by
  have h : (initialOK (boxAt 40 21) (cachedGrid 40 21) base40_21 &&
      basicTree 40 21 base40_21) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_21 : Prepared 40 21 := Or.inr ⟨base40_21,init40_21⟩
def base40_22 : Nat := baseWord 40 22
theorem init40_22 : initialOK (boxAt 40 22) (cachedGrid 40 22) base40_22 = true ∧
    basicTree 40 22 base40_22 = true := by
  have h : (initialOK (boxAt 40 22) (cachedGrid 40 22) base40_22 &&
      basicTree 40 22 base40_22) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_22 : Prepared 40 22 := Or.inr ⟨base40_22,init40_22⟩
def base40_23 : Nat := baseWord 40 23
theorem init40_23 : initialOK (boxAt 40 23) (cachedGrid 40 23) base40_23 = true ∧
    basicTree 40 23 base40_23 = true := by
  have h : (initialOK (boxAt 40 23) (cachedGrid 40 23) base40_23 &&
      basicTree 40 23 base40_23) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_23 : Prepared 40 23 := Or.inr ⟨base40_23,init40_23⟩
def base40_24 : Nat := baseWord 40 24
theorem init40_24 : initialOK (boxAt 40 24) (cachedGrid 40 24) base40_24 = true ∧
    basicTree 40 24 base40_24 = true := by
  have h : (initialOK (boxAt 40 24) (cachedGrid 40 24) base40_24 &&
      basicTree 40 24 base40_24) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_24 : Prepared 40 24 := Or.inr ⟨base40_24,init40_24⟩
def base40_25 : Nat := baseWord 40 25
theorem init40_25 : initialOK (boxAt 40 25) (cachedGrid 40 25) base40_25 = true ∧
    basicTree 40 25 base40_25 = true := by
  have h : (initialOK (boxAt 40 25) (cachedGrid 40 25) base40_25 &&
      basicTree 40 25 base40_25) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_25 : Prepared 40 25 := Or.inr ⟨base40_25,init40_25⟩
def base40_26 : Nat := baseWord 40 26
theorem init40_26 : initialOK (boxAt 40 26) (cachedGrid 40 26) base40_26 = true ∧
    basicTree 40 26 base40_26 = true := by
  have h : (initialOK (boxAt 40 26) (cachedGrid 40 26) base40_26 &&
      basicTree 40 26 base40_26) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_26 : Prepared 40 26 := Or.inr ⟨base40_26,init40_26⟩
def base40_27 : Nat := baseWord 40 27
theorem init40_27 : initialOK (boxAt 40 27) (cachedGrid 40 27) base40_27 = true ∧
    basicTree 40 27 base40_27 = true := by
  have h : (initialOK (boxAt 40 27) (cachedGrid 40 27) base40_27 &&
      basicTree 40 27 base40_27) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_27 : Prepared 40 27 := Or.inr ⟨base40_27,init40_27⟩
def base40_28 : Nat := baseWord 40 28
theorem init40_28 : initialOK (boxAt 40 28) (cachedGrid 40 28) base40_28 = true ∧
    basicTree 40 28 base40_28 = true := by
  have h : (initialOK (boxAt 40 28) (cachedGrid 40 28) base40_28 &&
      basicTree 40 28 base40_28) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_28 : Prepared 40 28 := Or.inr ⟨base40_28,init40_28⟩
def base40_29 : Nat := baseWord 40 29
theorem init40_29 : initialOK (boxAt 40 29) (cachedGrid 40 29) base40_29 = true ∧
    basicTree 40 29 base40_29 = true := by
  have h : (initialOK (boxAt 40 29) (cachedGrid 40 29) base40_29 &&
      basicTree 40 29 base40_29) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_29 : Prepared 40 29 := Or.inr ⟨base40_29,init40_29⟩
def base40_30 : Nat := baseWord 40 30
theorem init40_30 : initialOK (boxAt 40 30) (cachedGrid 40 30) base40_30 = true ∧
    basicTree 40 30 base40_30 = true := by
  have h : (initialOK (boxAt 40 30) (cachedGrid 40 30) base40_30 &&
      basicTree 40 30 base40_30) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_30 : Prepared 40 30 := Or.inr ⟨base40_30,init40_30⟩
def base40_31 : Nat := baseWord 40 31
theorem init40_31 : initialOK (boxAt 40 31) (cachedGrid 40 31) base40_31 = true ∧
    basicTree 40 31 base40_31 = true := by
  have h : (initialOK (boxAt 40 31) (cachedGrid 40 31) base40_31 &&
      basicTree 40 31 base40_31) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_31 : Prepared 40 31 := Or.inr ⟨base40_31,init40_31⟩

end Stage8Universal.D512
