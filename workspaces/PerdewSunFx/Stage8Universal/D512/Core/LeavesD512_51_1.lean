import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base51_16 : Nat := baseWord 51 16
theorem init51_16 : initialOK (boxAt 51 16) (cachedGrid 51 16) base51_16 = true ∧
    basicTree 51 16 base51_16 = true := by
  have h : (initialOK (boxAt 51 16) (cachedGrid 51 16) base51_16 &&
      basicTree 51 16 base51_16) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_16 : Prepared 51 16 := Or.inr ⟨base51_16,init51_16⟩
def base51_17 : Nat := baseWord 51 17
theorem init51_17 : initialOK (boxAt 51 17) (cachedGrid 51 17) base51_17 = true ∧
    basicTree 51 17 base51_17 = true := by
  have h : (initialOK (boxAt 51 17) (cachedGrid 51 17) base51_17 &&
      basicTree 51 17 base51_17) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_17 : Prepared 51 17 := Or.inr ⟨base51_17,init51_17⟩
def base51_18 : Nat := baseWord 51 18
theorem init51_18 : initialOK (boxAt 51 18) (cachedGrid 51 18) base51_18 = true ∧
    basicTree 51 18 base51_18 = true := by
  have h : (initialOK (boxAt 51 18) (cachedGrid 51 18) base51_18 &&
      basicTree 51 18 base51_18) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_18 : Prepared 51 18 := Or.inr ⟨base51_18,init51_18⟩
def base51_19 : Nat := baseWord 51 19
theorem init51_19 : initialOK (boxAt 51 19) (cachedGrid 51 19) base51_19 = true ∧
    basicTree 51 19 base51_19 = true := by
  have h : (initialOK (boxAt 51 19) (cachedGrid 51 19) base51_19 &&
      basicTree 51 19 base51_19) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_19 : Prepared 51 19 := Or.inr ⟨base51_19,init51_19⟩
def base51_20 : Nat := baseWord 51 20
theorem init51_20 : initialOK (boxAt 51 20) (cachedGrid 51 20) base51_20 = true ∧
    basicTree 51 20 base51_20 = true := by
  have h : (initialOK (boxAt 51 20) (cachedGrid 51 20) base51_20 &&
      basicTree 51 20 base51_20) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_20 : Prepared 51 20 := Or.inr ⟨base51_20,init51_20⟩
def base51_21 : Nat := baseWord 51 21
theorem init51_21 : initialOK (boxAt 51 21) (cachedGrid 51 21) base51_21 = true ∧
    basicTree 51 21 base51_21 = true := by
  have h : (initialOK (boxAt 51 21) (cachedGrid 51 21) base51_21 &&
      basicTree 51 21 base51_21) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_21 : Prepared 51 21 := Or.inr ⟨base51_21,init51_21⟩
def base51_22 : Nat := baseWord 51 22
theorem init51_22 : initialOK (boxAt 51 22) (cachedGrid 51 22) base51_22 = true ∧
    basicTree 51 22 base51_22 = true := by
  have h : (initialOK (boxAt 51 22) (cachedGrid 51 22) base51_22 &&
      basicTree 51 22 base51_22) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_22 : Prepared 51 22 := Or.inr ⟨base51_22,init51_22⟩
def base51_23 : Nat := baseWord 51 23
theorem init51_23 : initialOK (boxAt 51 23) (cachedGrid 51 23) base51_23 = true ∧
    basicTree 51 23 base51_23 = true := by
  have h : (initialOK (boxAt 51 23) (cachedGrid 51 23) base51_23 &&
      basicTree 51 23 base51_23) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_23 : Prepared 51 23 := Or.inr ⟨base51_23,init51_23⟩
def base51_24 : Nat := baseWord 51 24
theorem init51_24 : initialOK (boxAt 51 24) (cachedGrid 51 24) base51_24 = true ∧
    basicTree 51 24 base51_24 = true := by
  have h : (initialOK (boxAt 51 24) (cachedGrid 51 24) base51_24 &&
      basicTree 51 24 base51_24) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_24 : Prepared 51 24 := Or.inr ⟨base51_24,init51_24⟩
def base51_25 : Nat := baseWord 51 25
theorem init51_25 : initialOK (boxAt 51 25) (cachedGrid 51 25) base51_25 = true ∧
    basicTree 51 25 base51_25 = true := by
  have h : (initialOK (boxAt 51 25) (cachedGrid 51 25) base51_25 &&
      basicTree 51 25 base51_25) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_25 : Prepared 51 25 := Or.inr ⟨base51_25,init51_25⟩
def base51_26 : Nat := baseWord 51 26
theorem init51_26 : initialOK (boxAt 51 26) (cachedGrid 51 26) base51_26 = true ∧
    basicTree 51 26 base51_26 = true := by
  have h : (initialOK (boxAt 51 26) (cachedGrid 51 26) base51_26 &&
      basicTree 51 26 base51_26) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_26 : Prepared 51 26 := Or.inr ⟨base51_26,init51_26⟩
def base51_27 : Nat := baseWord 51 27
theorem init51_27 : initialOK (boxAt 51 27) (cachedGrid 51 27) base51_27 = true ∧
    basicTree 51 27 base51_27 = true := by
  have h : (initialOK (boxAt 51 27) (cachedGrid 51 27) base51_27 &&
      basicTree 51 27 base51_27) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_27 : Prepared 51 27 := Or.inr ⟨base51_27,init51_27⟩
def base51_28 : Nat := baseWord 51 28
theorem init51_28 : initialOK (boxAt 51 28) (cachedGrid 51 28) base51_28 = true ∧
    basicTree 51 28 base51_28 = true := by
  have h : (initialOK (boxAt 51 28) (cachedGrid 51 28) base51_28 &&
      basicTree 51 28 base51_28) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_28 : Prepared 51 28 := Or.inr ⟨base51_28,init51_28⟩
def base51_29 : Nat := baseWord 51 29
theorem init51_29 : initialOK (boxAt 51 29) (cachedGrid 51 29) base51_29 = true ∧
    basicTree 51 29 base51_29 = true := by
  have h : (initialOK (boxAt 51 29) (cachedGrid 51 29) base51_29 &&
      basicTree 51 29 base51_29) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_29 : Prepared 51 29 := Or.inr ⟨base51_29,init51_29⟩
def base51_30 : Nat := baseWord 51 30
theorem init51_30 : initialOK (boxAt 51 30) (cachedGrid 51 30) base51_30 = true ∧
    basicTree 51 30 base51_30 = true := by
  have h : (initialOK (boxAt 51 30) (cachedGrid 51 30) base51_30 &&
      basicTree 51 30 base51_30) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_30 : Prepared 51 30 := Or.inr ⟨base51_30,init51_30⟩
def base51_31 : Nat := baseWord 51 31
theorem init51_31 : initialOK (boxAt 51 31) (cachedGrid 51 31) base51_31 = true ∧
    basicTree 51 31 base51_31 = true := by
  have h : (initialOK (boxAt 51 31) (cachedGrid 51 31) base51_31 &&
      basicTree 51 31 base51_31) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_31 : Prepared 51 31 := Or.inr ⟨base51_31,init51_31⟩

end Stage8Universal.D512
