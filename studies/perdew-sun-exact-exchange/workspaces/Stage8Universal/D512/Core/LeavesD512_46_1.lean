import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base46_16 : Nat := baseWord 46 16
theorem init46_16 : initialOK (boxAt 46 16) (cachedGrid 46 16) base46_16 = true ∧
    basicTree 46 16 base46_16 = true := by
  have h : (initialOK (boxAt 46 16) (cachedGrid 46 16) base46_16 &&
      basicTree 46 16 base46_16) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_16 : Prepared 46 16 := Or.inr ⟨base46_16,init46_16⟩
def base46_17 : Nat := baseWord 46 17
theorem init46_17 : initialOK (boxAt 46 17) (cachedGrid 46 17) base46_17 = true ∧
    basicTree 46 17 base46_17 = true := by
  have h : (initialOK (boxAt 46 17) (cachedGrid 46 17) base46_17 &&
      basicTree 46 17 base46_17) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_17 : Prepared 46 17 := Or.inr ⟨base46_17,init46_17⟩
def base46_18 : Nat := baseWord 46 18
theorem init46_18 : initialOK (boxAt 46 18) (cachedGrid 46 18) base46_18 = true ∧
    basicTree 46 18 base46_18 = true := by
  have h : (initialOK (boxAt 46 18) (cachedGrid 46 18) base46_18 &&
      basicTree 46 18 base46_18) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_18 : Prepared 46 18 := Or.inr ⟨base46_18,init46_18⟩
def base46_19 : Nat := baseWord 46 19
theorem init46_19 : initialOK (boxAt 46 19) (cachedGrid 46 19) base46_19 = true ∧
    basicTree 46 19 base46_19 = true := by
  have h : (initialOK (boxAt 46 19) (cachedGrid 46 19) base46_19 &&
      basicTree 46 19 base46_19) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_19 : Prepared 46 19 := Or.inr ⟨base46_19,init46_19⟩
def base46_20 : Nat := baseWord 46 20
theorem init46_20 : initialOK (boxAt 46 20) (cachedGrid 46 20) base46_20 = true ∧
    basicTree 46 20 base46_20 = true := by
  have h : (initialOK (boxAt 46 20) (cachedGrid 46 20) base46_20 &&
      basicTree 46 20 base46_20) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_20 : Prepared 46 20 := Or.inr ⟨base46_20,init46_20⟩
def base46_21 : Nat := baseWord 46 21
theorem init46_21 : initialOK (boxAt 46 21) (cachedGrid 46 21) base46_21 = true ∧
    basicTree 46 21 base46_21 = true := by
  have h : (initialOK (boxAt 46 21) (cachedGrid 46 21) base46_21 &&
      basicTree 46 21 base46_21) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_21 : Prepared 46 21 := Or.inr ⟨base46_21,init46_21⟩
def base46_22 : Nat := baseWord 46 22
theorem init46_22 : initialOK (boxAt 46 22) (cachedGrid 46 22) base46_22 = true ∧
    basicTree 46 22 base46_22 = true := by
  have h : (initialOK (boxAt 46 22) (cachedGrid 46 22) base46_22 &&
      basicTree 46 22 base46_22) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_22 : Prepared 46 22 := Or.inr ⟨base46_22,init46_22⟩
def base46_23 : Nat := baseWord 46 23
theorem init46_23 : initialOK (boxAt 46 23) (cachedGrid 46 23) base46_23 = true ∧
    basicTree 46 23 base46_23 = true := by
  have h : (initialOK (boxAt 46 23) (cachedGrid 46 23) base46_23 &&
      basicTree 46 23 base46_23) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_23 : Prepared 46 23 := Or.inr ⟨base46_23,init46_23⟩
def base46_24 : Nat := baseWord 46 24
theorem init46_24 : initialOK (boxAt 46 24) (cachedGrid 46 24) base46_24 = true ∧
    basicTree 46 24 base46_24 = true := by
  have h : (initialOK (boxAt 46 24) (cachedGrid 46 24) base46_24 &&
      basicTree 46 24 base46_24) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_24 : Prepared 46 24 := Or.inr ⟨base46_24,init46_24⟩
def base46_25 : Nat := baseWord 46 25
theorem init46_25 : initialOK (boxAt 46 25) (cachedGrid 46 25) base46_25 = true ∧
    basicTree 46 25 base46_25 = true := by
  have h : (initialOK (boxAt 46 25) (cachedGrid 46 25) base46_25 &&
      basicTree 46 25 base46_25) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_25 : Prepared 46 25 := Or.inr ⟨base46_25,init46_25⟩
def base46_26 : Nat := baseWord 46 26
theorem init46_26 : initialOK (boxAt 46 26) (cachedGrid 46 26) base46_26 = true ∧
    basicTree 46 26 base46_26 = true := by
  have h : (initialOK (boxAt 46 26) (cachedGrid 46 26) base46_26 &&
      basicTree 46 26 base46_26) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_26 : Prepared 46 26 := Or.inr ⟨base46_26,init46_26⟩
def base46_27 : Nat := baseWord 46 27
theorem init46_27 : initialOK (boxAt 46 27) (cachedGrid 46 27) base46_27 = true ∧
    basicTree 46 27 base46_27 = true := by
  have h : (initialOK (boxAt 46 27) (cachedGrid 46 27) base46_27 &&
      basicTree 46 27 base46_27) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_27 : Prepared 46 27 := Or.inr ⟨base46_27,init46_27⟩
def base46_28 : Nat := baseWord 46 28
theorem init46_28 : initialOK (boxAt 46 28) (cachedGrid 46 28) base46_28 = true ∧
    basicTree 46 28 base46_28 = true := by
  have h : (initialOK (boxAt 46 28) (cachedGrid 46 28) base46_28 &&
      basicTree 46 28 base46_28) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_28 : Prepared 46 28 := Or.inr ⟨base46_28,init46_28⟩
def base46_29 : Nat := baseWord 46 29
theorem init46_29 : initialOK (boxAt 46 29) (cachedGrid 46 29) base46_29 = true ∧
    basicTree 46 29 base46_29 = true := by
  have h : (initialOK (boxAt 46 29) (cachedGrid 46 29) base46_29 &&
      basicTree 46 29 base46_29) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_29 : Prepared 46 29 := Or.inr ⟨base46_29,init46_29⟩
def base46_30 : Nat := baseWord 46 30
theorem init46_30 : initialOK (boxAt 46 30) (cachedGrid 46 30) base46_30 = true ∧
    basicTree 46 30 base46_30 = true := by
  have h : (initialOK (boxAt 46 30) (cachedGrid 46 30) base46_30 &&
      basicTree 46 30 base46_30) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_30 : Prepared 46 30 := Or.inr ⟨base46_30,init46_30⟩
def base46_31 : Nat := baseWord 46 31
theorem init46_31 : initialOK (boxAt 46 31) (cachedGrid 46 31) base46_31 = true ∧
    basicTree 46 31 base46_31 = true := by
  have h : (initialOK (boxAt 46 31) (cachedGrid 46 31) base46_31 &&
      basicTree 46 31 base46_31) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_31 : Prepared 46 31 := Or.inr ⟨base46_31,init46_31⟩

end Stage8Universal.D512
