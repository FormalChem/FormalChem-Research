import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base47_16 : Nat := baseWord 47 16
theorem init47_16 : initialOK (boxAt 47 16) (cachedGrid 47 16) base47_16 = true ∧
    basicTree 47 16 base47_16 = true := by
  have h : (initialOK (boxAt 47 16) (cachedGrid 47 16) base47_16 &&
      basicTree 47 16 base47_16) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_16 : Prepared 47 16 := Or.inr ⟨base47_16,init47_16⟩
def base47_17 : Nat := baseWord 47 17
theorem init47_17 : initialOK (boxAt 47 17) (cachedGrid 47 17) base47_17 = true ∧
    basicTree 47 17 base47_17 = true := by
  have h : (initialOK (boxAt 47 17) (cachedGrid 47 17) base47_17 &&
      basicTree 47 17 base47_17) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_17 : Prepared 47 17 := Or.inr ⟨base47_17,init47_17⟩
def base47_18 : Nat := baseWord 47 18
theorem init47_18 : initialOK (boxAt 47 18) (cachedGrid 47 18) base47_18 = true ∧
    basicTree 47 18 base47_18 = true := by
  have h : (initialOK (boxAt 47 18) (cachedGrid 47 18) base47_18 &&
      basicTree 47 18 base47_18) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_18 : Prepared 47 18 := Or.inr ⟨base47_18,init47_18⟩
def base47_19 : Nat := baseWord 47 19
theorem init47_19 : initialOK (boxAt 47 19) (cachedGrid 47 19) base47_19 = true ∧
    basicTree 47 19 base47_19 = true := by
  have h : (initialOK (boxAt 47 19) (cachedGrid 47 19) base47_19 &&
      basicTree 47 19 base47_19) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_19 : Prepared 47 19 := Or.inr ⟨base47_19,init47_19⟩
def base47_20 : Nat := baseWord 47 20
theorem init47_20 : initialOK (boxAt 47 20) (cachedGrid 47 20) base47_20 = true ∧
    basicTree 47 20 base47_20 = true := by
  have h : (initialOK (boxAt 47 20) (cachedGrid 47 20) base47_20 &&
      basicTree 47 20 base47_20) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_20 : Prepared 47 20 := Or.inr ⟨base47_20,init47_20⟩
def base47_21 : Nat := baseWord 47 21
theorem init47_21 : initialOK (boxAt 47 21) (cachedGrid 47 21) base47_21 = true ∧
    basicTree 47 21 base47_21 = true := by
  have h : (initialOK (boxAt 47 21) (cachedGrid 47 21) base47_21 &&
      basicTree 47 21 base47_21) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_21 : Prepared 47 21 := Or.inr ⟨base47_21,init47_21⟩
def base47_22 : Nat := baseWord 47 22
theorem init47_22 : initialOK (boxAt 47 22) (cachedGrid 47 22) base47_22 = true ∧
    basicTree 47 22 base47_22 = true := by
  have h : (initialOK (boxAt 47 22) (cachedGrid 47 22) base47_22 &&
      basicTree 47 22 base47_22) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_22 : Prepared 47 22 := Or.inr ⟨base47_22,init47_22⟩
def base47_23 : Nat := baseWord 47 23
theorem init47_23 : initialOK (boxAt 47 23) (cachedGrid 47 23) base47_23 = true ∧
    basicTree 47 23 base47_23 = true := by
  have h : (initialOK (boxAt 47 23) (cachedGrid 47 23) base47_23 &&
      basicTree 47 23 base47_23) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_23 : Prepared 47 23 := Or.inr ⟨base47_23,init47_23⟩
def base47_24 : Nat := baseWord 47 24
theorem init47_24 : initialOK (boxAt 47 24) (cachedGrid 47 24) base47_24 = true ∧
    basicTree 47 24 base47_24 = true := by
  have h : (initialOK (boxAt 47 24) (cachedGrid 47 24) base47_24 &&
      basicTree 47 24 base47_24) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_24 : Prepared 47 24 := Or.inr ⟨base47_24,init47_24⟩
def base47_25 : Nat := baseWord 47 25
theorem init47_25 : initialOK (boxAt 47 25) (cachedGrid 47 25) base47_25 = true ∧
    basicTree 47 25 base47_25 = true := by
  have h : (initialOK (boxAt 47 25) (cachedGrid 47 25) base47_25 &&
      basicTree 47 25 base47_25) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_25 : Prepared 47 25 := Or.inr ⟨base47_25,init47_25⟩
def base47_26 : Nat := baseWord 47 26
theorem init47_26 : initialOK (boxAt 47 26) (cachedGrid 47 26) base47_26 = true ∧
    basicTree 47 26 base47_26 = true := by
  have h : (initialOK (boxAt 47 26) (cachedGrid 47 26) base47_26 &&
      basicTree 47 26 base47_26) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_26 : Prepared 47 26 := Or.inr ⟨base47_26,init47_26⟩
def base47_27 : Nat := baseWord 47 27
theorem init47_27 : initialOK (boxAt 47 27) (cachedGrid 47 27) base47_27 = true ∧
    basicTree 47 27 base47_27 = true := by
  have h : (initialOK (boxAt 47 27) (cachedGrid 47 27) base47_27 &&
      basicTree 47 27 base47_27) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_27 : Prepared 47 27 := Or.inr ⟨base47_27,init47_27⟩
def base47_28 : Nat := baseWord 47 28
theorem init47_28 : initialOK (boxAt 47 28) (cachedGrid 47 28) base47_28 = true ∧
    basicTree 47 28 base47_28 = true := by
  have h : (initialOK (boxAt 47 28) (cachedGrid 47 28) base47_28 &&
      basicTree 47 28 base47_28) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_28 : Prepared 47 28 := Or.inr ⟨base47_28,init47_28⟩
def base47_29 : Nat := baseWord 47 29
theorem init47_29 : initialOK (boxAt 47 29) (cachedGrid 47 29) base47_29 = true ∧
    basicTree 47 29 base47_29 = true := by
  have h : (initialOK (boxAt 47 29) (cachedGrid 47 29) base47_29 &&
      basicTree 47 29 base47_29) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_29 : Prepared 47 29 := Or.inr ⟨base47_29,init47_29⟩
def base47_30 : Nat := baseWord 47 30
theorem init47_30 : initialOK (boxAt 47 30) (cachedGrid 47 30) base47_30 = true ∧
    basicTree 47 30 base47_30 = true := by
  have h : (initialOK (boxAt 47 30) (cachedGrid 47 30) base47_30 &&
      basicTree 47 30 base47_30) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_30 : Prepared 47 30 := Or.inr ⟨base47_30,init47_30⟩
def base47_31 : Nat := baseWord 47 31
theorem init47_31 : initialOK (boxAt 47 31) (cachedGrid 47 31) base47_31 = true ∧
    basicTree 47 31 base47_31 = true := by
  have h : (initialOK (boxAt 47 31) (cachedGrid 47 31) base47_31 &&
      basicTree 47 31 base47_31) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_31 : Prepared 47 31 := Or.inr ⟨base47_31,init47_31⟩

end Stage8Universal.D512
