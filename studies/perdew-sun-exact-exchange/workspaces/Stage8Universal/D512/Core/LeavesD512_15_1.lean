import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base15_16 : Nat := baseWord 15 16
theorem init15_16 : initialOK (boxAt 15 16) (cachedGrid 15 16) base15_16 = true ∧
    basicTree 15 16 base15_16 = true := by
  have h : (initialOK (boxAt 15 16) (cachedGrid 15 16) base15_16 &&
      basicTree 15 16 base15_16) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_16 : Prepared 15 16 := Or.inr ⟨base15_16,init15_16⟩
def base15_17 : Nat := baseWord 15 17
theorem init15_17 : initialOK (boxAt 15 17) (cachedGrid 15 17) base15_17 = true ∧
    basicTree 15 17 base15_17 = true := by
  have h : (initialOK (boxAt 15 17) (cachedGrid 15 17) base15_17 &&
      basicTree 15 17 base15_17) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_17 : Prepared 15 17 := Or.inr ⟨base15_17,init15_17⟩
def base15_18 : Nat := baseWord 15 18
theorem init15_18 : initialOK (boxAt 15 18) (cachedGrid 15 18) base15_18 = true ∧
    basicTree 15 18 base15_18 = true := by
  have h : (initialOK (boxAt 15 18) (cachedGrid 15 18) base15_18 &&
      basicTree 15 18 base15_18) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_18 : Prepared 15 18 := Or.inr ⟨base15_18,init15_18⟩
def base15_19 : Nat := baseWord 15 19
theorem init15_19 : initialOK (boxAt 15 19) (cachedGrid 15 19) base15_19 = true ∧
    basicTree 15 19 base15_19 = true := by
  have h : (initialOK (boxAt 15 19) (cachedGrid 15 19) base15_19 &&
      basicTree 15 19 base15_19) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_19 : Prepared 15 19 := Or.inr ⟨base15_19,init15_19⟩
def base15_20 : Nat := baseWord 15 20
theorem init15_20 : initialOK (boxAt 15 20) (cachedGrid 15 20) base15_20 = true ∧
    basicTree 15 20 base15_20 = true := by
  have h : (initialOK (boxAt 15 20) (cachedGrid 15 20) base15_20 &&
      basicTree 15 20 base15_20) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_20 : Prepared 15 20 := Or.inr ⟨base15_20,init15_20⟩
def base15_21 : Nat := baseWord 15 21
theorem init15_21 : initialOK (boxAt 15 21) (cachedGrid 15 21) base15_21 = true ∧
    basicTree 15 21 base15_21 = true := by
  have h : (initialOK (boxAt 15 21) (cachedGrid 15 21) base15_21 &&
      basicTree 15 21 base15_21) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_21 : Prepared 15 21 := Or.inr ⟨base15_21,init15_21⟩
def base15_22 : Nat := baseWord 15 22
theorem init15_22 : initialOK (boxAt 15 22) (cachedGrid 15 22) base15_22 = true ∧
    basicTree 15 22 base15_22 = true := by
  have h : (initialOK (boxAt 15 22) (cachedGrid 15 22) base15_22 &&
      basicTree 15 22 base15_22) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_22 : Prepared 15 22 := Or.inr ⟨base15_22,init15_22⟩
def base15_23 : Nat := baseWord 15 23
theorem init15_23 : initialOK (boxAt 15 23) (cachedGrid 15 23) base15_23 = true ∧
    basicTree 15 23 base15_23 = true := by
  have h : (initialOK (boxAt 15 23) (cachedGrid 15 23) base15_23 &&
      basicTree 15 23 base15_23) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_23 : Prepared 15 23 := Or.inr ⟨base15_23,init15_23⟩
def base15_24 : Nat := baseWord 15 24
theorem init15_24 : initialOK (boxAt 15 24) (cachedGrid 15 24) base15_24 = true ∧
    basicTree 15 24 base15_24 = true := by
  have h : (initialOK (boxAt 15 24) (cachedGrid 15 24) base15_24 &&
      basicTree 15 24 base15_24) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_24 : Prepared 15 24 := Or.inr ⟨base15_24,init15_24⟩
def base15_25 : Nat := baseWord 15 25
theorem init15_25 : initialOK (boxAt 15 25) (cachedGrid 15 25) base15_25 = true ∧
    basicTree 15 25 base15_25 = true := by
  have h : (initialOK (boxAt 15 25) (cachedGrid 15 25) base15_25 &&
      basicTree 15 25 base15_25) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_25 : Prepared 15 25 := Or.inr ⟨base15_25,init15_25⟩
def base15_26 : Nat := baseWord 15 26
theorem init15_26 : initialOK (boxAt 15 26) (cachedGrid 15 26) base15_26 = true ∧
    basicTree 15 26 base15_26 = true := by
  have h : (initialOK (boxAt 15 26) (cachedGrid 15 26) base15_26 &&
      basicTree 15 26 base15_26) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_26 : Prepared 15 26 := Or.inr ⟨base15_26,init15_26⟩
def base15_27 : Nat := baseWord 15 27
theorem init15_27 : initialOK (boxAt 15 27) (cachedGrid 15 27) base15_27 = true ∧
    basicTree 15 27 base15_27 = true := by
  have h : (initialOK (boxAt 15 27) (cachedGrid 15 27) base15_27 &&
      basicTree 15 27 base15_27) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_27 : Prepared 15 27 := Or.inr ⟨base15_27,init15_27⟩
def base15_28 : Nat := baseWord 15 28
theorem init15_28 : initialOK (boxAt 15 28) (cachedGrid 15 28) base15_28 = true ∧
    basicTree 15 28 base15_28 = true := by
  have h : (initialOK (boxAt 15 28) (cachedGrid 15 28) base15_28 &&
      basicTree 15 28 base15_28) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_28 : Prepared 15 28 := Or.inr ⟨base15_28,init15_28⟩
def base15_29 : Nat := baseWord 15 29
theorem init15_29 : initialOK (boxAt 15 29) (cachedGrid 15 29) base15_29 = true ∧
    basicTree 15 29 base15_29 = true := by
  have h : (initialOK (boxAt 15 29) (cachedGrid 15 29) base15_29 &&
      basicTree 15 29 base15_29) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_29 : Prepared 15 29 := Or.inr ⟨base15_29,init15_29⟩
def base15_30 : Nat := baseWord 15 30
theorem init15_30 : initialOK (boxAt 15 30) (cachedGrid 15 30) base15_30 = true ∧
    basicTree 15 30 base15_30 = true := by
  have h : (initialOK (boxAt 15 30) (cachedGrid 15 30) base15_30 &&
      basicTree 15 30 base15_30) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_30 : Prepared 15 30 := Or.inr ⟨base15_30,init15_30⟩
def base15_31 : Nat := baseWord 15 31
theorem init15_31 : initialOK (boxAt 15 31) (cachedGrid 15 31) base15_31 = true ∧
    basicTree 15 31 base15_31 = true := by
  have h : (initialOK (boxAt 15 31) (cachedGrid 15 31) base15_31 &&
      basicTree 15 31 base15_31) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_31 : Prepared 15 31 := Or.inr ⟨base15_31,init15_31⟩

end Stage8Universal.D512
