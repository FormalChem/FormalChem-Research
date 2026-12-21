import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base56_16 : Nat := baseWord 56 16
theorem init56_16 : initialOK (boxAt 56 16) (cachedGrid 56 16) base56_16 = true ∧
    basicTree 56 16 base56_16 = true := by
  have h : (initialOK (boxAt 56 16) (cachedGrid 56 16) base56_16 &&
      basicTree 56 16 base56_16) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_16 : Prepared 56 16 := Or.inr ⟨base56_16,init56_16⟩
def base56_17 : Nat := baseWord 56 17
theorem init56_17 : initialOK (boxAt 56 17) (cachedGrid 56 17) base56_17 = true ∧
    basicTree 56 17 base56_17 = true := by
  have h : (initialOK (boxAt 56 17) (cachedGrid 56 17) base56_17 &&
      basicTree 56 17 base56_17) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_17 : Prepared 56 17 := Or.inr ⟨base56_17,init56_17⟩
def base56_18 : Nat := baseWord 56 18
theorem init56_18 : initialOK (boxAt 56 18) (cachedGrid 56 18) base56_18 = true ∧
    basicTree 56 18 base56_18 = true := by
  have h : (initialOK (boxAt 56 18) (cachedGrid 56 18) base56_18 &&
      basicTree 56 18 base56_18) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_18 : Prepared 56 18 := Or.inr ⟨base56_18,init56_18⟩
def base56_19 : Nat := baseWord 56 19
theorem init56_19 : initialOK (boxAt 56 19) (cachedGrid 56 19) base56_19 = true ∧
    basicTree 56 19 base56_19 = true := by
  have h : (initialOK (boxAt 56 19) (cachedGrid 56 19) base56_19 &&
      basicTree 56 19 base56_19) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_19 : Prepared 56 19 := Or.inr ⟨base56_19,init56_19⟩
def base56_20 : Nat := baseWord 56 20
theorem init56_20 : initialOK (boxAt 56 20) (cachedGrid 56 20) base56_20 = true ∧
    basicTree 56 20 base56_20 = true := by
  have h : (initialOK (boxAt 56 20) (cachedGrid 56 20) base56_20 &&
      basicTree 56 20 base56_20) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_20 : Prepared 56 20 := Or.inr ⟨base56_20,init56_20⟩
def base56_21 : Nat := baseWord 56 21
theorem init56_21 : initialOK (boxAt 56 21) (cachedGrid 56 21) base56_21 = true ∧
    basicTree 56 21 base56_21 = true := by
  have h : (initialOK (boxAt 56 21) (cachedGrid 56 21) base56_21 &&
      basicTree 56 21 base56_21) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_21 : Prepared 56 21 := Or.inr ⟨base56_21,init56_21⟩
def base56_22 : Nat := baseWord 56 22
theorem init56_22 : initialOK (boxAt 56 22) (cachedGrid 56 22) base56_22 = true ∧
    basicTree 56 22 base56_22 = true := by
  have h : (initialOK (boxAt 56 22) (cachedGrid 56 22) base56_22 &&
      basicTree 56 22 base56_22) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_22 : Prepared 56 22 := Or.inr ⟨base56_22,init56_22⟩
def base56_23 : Nat := baseWord 56 23
theorem init56_23 : initialOK (boxAt 56 23) (cachedGrid 56 23) base56_23 = true ∧
    basicTree 56 23 base56_23 = true := by
  have h : (initialOK (boxAt 56 23) (cachedGrid 56 23) base56_23 &&
      basicTree 56 23 base56_23) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_23 : Prepared 56 23 := Or.inr ⟨base56_23,init56_23⟩
def base56_24 : Nat := baseWord 56 24
theorem init56_24 : initialOK (boxAt 56 24) (cachedGrid 56 24) base56_24 = true ∧
    basicTree 56 24 base56_24 = true := by
  have h : (initialOK (boxAt 56 24) (cachedGrid 56 24) base56_24 &&
      basicTree 56 24 base56_24) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_24 : Prepared 56 24 := Or.inr ⟨base56_24,init56_24⟩
def base56_25 : Nat := baseWord 56 25
theorem init56_25 : initialOK (boxAt 56 25) (cachedGrid 56 25) base56_25 = true ∧
    basicTree 56 25 base56_25 = true := by
  have h : (initialOK (boxAt 56 25) (cachedGrid 56 25) base56_25 &&
      basicTree 56 25 base56_25) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_25 : Prepared 56 25 := Or.inr ⟨base56_25,init56_25⟩
def base56_26 : Nat := baseWord 56 26
theorem init56_26 : initialOK (boxAt 56 26) (cachedGrid 56 26) base56_26 = true ∧
    basicTree 56 26 base56_26 = true := by
  have h : (initialOK (boxAt 56 26) (cachedGrid 56 26) base56_26 &&
      basicTree 56 26 base56_26) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_26 : Prepared 56 26 := Or.inr ⟨base56_26,init56_26⟩
def base56_27 : Nat := baseWord 56 27
theorem init56_27 : initialOK (boxAt 56 27) (cachedGrid 56 27) base56_27 = true ∧
    basicTree 56 27 base56_27 = true := by
  have h : (initialOK (boxAt 56 27) (cachedGrid 56 27) base56_27 &&
      basicTree 56 27 base56_27) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_27 : Prepared 56 27 := Or.inr ⟨base56_27,init56_27⟩
def base56_28 : Nat := baseWord 56 28
theorem init56_28 : initialOK (boxAt 56 28) (cachedGrid 56 28) base56_28 = true ∧
    basicTree 56 28 base56_28 = true := by
  have h : (initialOK (boxAt 56 28) (cachedGrid 56 28) base56_28 &&
      basicTree 56 28 base56_28) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_28 : Prepared 56 28 := Or.inr ⟨base56_28,init56_28⟩
def base56_29 : Nat := baseWord 56 29
theorem init56_29 : initialOK (boxAt 56 29) (cachedGrid 56 29) base56_29 = true ∧
    basicTree 56 29 base56_29 = true := by
  have h : (initialOK (boxAt 56 29) (cachedGrid 56 29) base56_29 &&
      basicTree 56 29 base56_29) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_29 : Prepared 56 29 := Or.inr ⟨base56_29,init56_29⟩
def base56_30 : Nat := baseWord 56 30
theorem init56_30 : initialOK (boxAt 56 30) (cachedGrid 56 30) base56_30 = true ∧
    basicTree 56 30 base56_30 = true := by
  have h : (initialOK (boxAt 56 30) (cachedGrid 56 30) base56_30 &&
      basicTree 56 30 base56_30) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_30 : Prepared 56 30 := Or.inr ⟨base56_30,init56_30⟩
def base56_31 : Nat := baseWord 56 31
theorem init56_31 : initialOK (boxAt 56 31) (cachedGrid 56 31) base56_31 = true ∧
    basicTree 56 31 base56_31 = true := by
  have h : (initialOK (boxAt 56 31) (cachedGrid 56 31) base56_31 &&
      basicTree 56 31 base56_31) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_31 : Prepared 56 31 := Or.inr ⟨base56_31,init56_31⟩

end Stage8Universal.D512
