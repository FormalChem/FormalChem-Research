import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base71_16 : Nat := baseWord 71 16
theorem init71_16 : initialOK (boxAt 71 16) (cachedGrid 71 16) base71_16 = true ∧
    basicTree 71 16 base71_16 = true := by
  have h : (initialOK (boxAt 71 16) (cachedGrid 71 16) base71_16 &&
      basicTree 71 16 base71_16) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_16 : Prepared 71 16 := Or.inr ⟨base71_16,init71_16⟩
def base71_17 : Nat := baseWord 71 17
theorem init71_17 : initialOK (boxAt 71 17) (cachedGrid 71 17) base71_17 = true ∧
    basicTree 71 17 base71_17 = true := by
  have h : (initialOK (boxAt 71 17) (cachedGrid 71 17) base71_17 &&
      basicTree 71 17 base71_17) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_17 : Prepared 71 17 := Or.inr ⟨base71_17,init71_17⟩
def base71_18 : Nat := baseWord 71 18
theorem init71_18 : initialOK (boxAt 71 18) (cachedGrid 71 18) base71_18 = true ∧
    basicTree 71 18 base71_18 = true := by
  have h : (initialOK (boxAt 71 18) (cachedGrid 71 18) base71_18 &&
      basicTree 71 18 base71_18) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_18 : Prepared 71 18 := Or.inr ⟨base71_18,init71_18⟩
def base71_19 : Nat := baseWord 71 19
theorem init71_19 : initialOK (boxAt 71 19) (cachedGrid 71 19) base71_19 = true ∧
    basicTree 71 19 base71_19 = true := by
  have h : (initialOK (boxAt 71 19) (cachedGrid 71 19) base71_19 &&
      basicTree 71 19 base71_19) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_19 : Prepared 71 19 := Or.inr ⟨base71_19,init71_19⟩
def base71_20 : Nat := baseWord 71 20
theorem init71_20 : initialOK (boxAt 71 20) (cachedGrid 71 20) base71_20 = true ∧
    basicTree 71 20 base71_20 = true := by
  have h : (initialOK (boxAt 71 20) (cachedGrid 71 20) base71_20 &&
      basicTree 71 20 base71_20) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_20 : Prepared 71 20 := Or.inr ⟨base71_20,init71_20⟩
def base71_21 : Nat := baseWord 71 21
theorem init71_21 : initialOK (boxAt 71 21) (cachedGrid 71 21) base71_21 = true ∧
    basicTree 71 21 base71_21 = true := by
  have h : (initialOK (boxAt 71 21) (cachedGrid 71 21) base71_21 &&
      basicTree 71 21 base71_21) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_21 : Prepared 71 21 := Or.inr ⟨base71_21,init71_21⟩
def base71_22 : Nat := baseWord 71 22
theorem init71_22 : initialOK (boxAt 71 22) (cachedGrid 71 22) base71_22 = true ∧
    basicTree 71 22 base71_22 = true := by
  have h : (initialOK (boxAt 71 22) (cachedGrid 71 22) base71_22 &&
      basicTree 71 22 base71_22) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_22 : Prepared 71 22 := Or.inr ⟨base71_22,init71_22⟩
def base71_23 : Nat := baseWord 71 23
theorem init71_23 : initialOK (boxAt 71 23) (cachedGrid 71 23) base71_23 = true ∧
    basicTree 71 23 base71_23 = true := by
  have h : (initialOK (boxAt 71 23) (cachedGrid 71 23) base71_23 &&
      basicTree 71 23 base71_23) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_23 : Prepared 71 23 := Or.inr ⟨base71_23,init71_23⟩
def base71_24 : Nat := baseWord 71 24
theorem init71_24 : initialOK (boxAt 71 24) (cachedGrid 71 24) base71_24 = true ∧
    basicTree 71 24 base71_24 = true := by
  have h : (initialOK (boxAt 71 24) (cachedGrid 71 24) base71_24 &&
      basicTree 71 24 base71_24) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_24 : Prepared 71 24 := Or.inr ⟨base71_24,init71_24⟩
def base71_25 : Nat := baseWord 71 25
theorem init71_25 : initialOK (boxAt 71 25) (cachedGrid 71 25) base71_25 = true ∧
    basicTree 71 25 base71_25 = true := by
  have h : (initialOK (boxAt 71 25) (cachedGrid 71 25) base71_25 &&
      basicTree 71 25 base71_25) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_25 : Prepared 71 25 := Or.inr ⟨base71_25,init71_25⟩
def base71_26 : Nat := baseWord 71 26
theorem init71_26 : initialOK (boxAt 71 26) (cachedGrid 71 26) base71_26 = true ∧
    basicTree 71 26 base71_26 = true := by
  have h : (initialOK (boxAt 71 26) (cachedGrid 71 26) base71_26 &&
      basicTree 71 26 base71_26) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_26 : Prepared 71 26 := Or.inr ⟨base71_26,init71_26⟩
def base71_27 : Nat := baseWord 71 27
theorem init71_27 : initialOK (boxAt 71 27) (cachedGrid 71 27) base71_27 = true ∧
    basicTree 71 27 base71_27 = true := by
  have h : (initialOK (boxAt 71 27) (cachedGrid 71 27) base71_27 &&
      basicTree 71 27 base71_27) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_27 : Prepared 71 27 := Or.inr ⟨base71_27,init71_27⟩
def base71_28 : Nat := baseWord 71 28
theorem init71_28 : initialOK (boxAt 71 28) (cachedGrid 71 28) base71_28 = true ∧
    basicTree 71 28 base71_28 = true := by
  have h : (initialOK (boxAt 71 28) (cachedGrid 71 28) base71_28 &&
      basicTree 71 28 base71_28) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_28 : Prepared 71 28 := Or.inr ⟨base71_28,init71_28⟩
def base71_29 : Nat := baseWord 71 29
theorem init71_29 : initialOK (boxAt 71 29) (cachedGrid 71 29) base71_29 = true ∧
    basicTree 71 29 base71_29 = true := by
  have h : (initialOK (boxAt 71 29) (cachedGrid 71 29) base71_29 &&
      basicTree 71 29 base71_29) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_29 : Prepared 71 29 := Or.inr ⟨base71_29,init71_29⟩
def base71_30 : Nat := baseWord 71 30
theorem init71_30 : initialOK (boxAt 71 30) (cachedGrid 71 30) base71_30 = true ∧
    basicTree 71 30 base71_30 = true := by
  have h : (initialOK (boxAt 71 30) (cachedGrid 71 30) base71_30 &&
      basicTree 71 30 base71_30) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_30 : Prepared 71 30 := Or.inr ⟨base71_30,init71_30⟩
def base71_31 : Nat := baseWord 71 31
theorem init71_31 : initialOK (boxAt 71 31) (cachedGrid 71 31) base71_31 = true ∧
    basicTree 71 31 base71_31 = true := by
  have h : (initialOK (boxAt 71 31) (cachedGrid 71 31) base71_31 &&
      basicTree 71 31 base71_31) = true := by
    rw [basicTree, treeAt_row 71 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep71_31 : Prepared 71 31 := Or.inr ⟨base71_31,init71_31⟩

end Stage8Universal.D512
