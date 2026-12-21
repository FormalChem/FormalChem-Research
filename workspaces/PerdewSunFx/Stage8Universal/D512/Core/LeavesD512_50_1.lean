import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base50_16 : Nat := baseWord 50 16
theorem init50_16 : initialOK (boxAt 50 16) (cachedGrid 50 16) base50_16 = true ∧
    basicTree 50 16 base50_16 = true := by
  have h : (initialOK (boxAt 50 16) (cachedGrid 50 16) base50_16 &&
      basicTree 50 16 base50_16) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_16 : Prepared 50 16 := Or.inr ⟨base50_16,init50_16⟩
def base50_17 : Nat := baseWord 50 17
theorem init50_17 : initialOK (boxAt 50 17) (cachedGrid 50 17) base50_17 = true ∧
    basicTree 50 17 base50_17 = true := by
  have h : (initialOK (boxAt 50 17) (cachedGrid 50 17) base50_17 &&
      basicTree 50 17 base50_17) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_17 : Prepared 50 17 := Or.inr ⟨base50_17,init50_17⟩
def base50_18 : Nat := baseWord 50 18
theorem init50_18 : initialOK (boxAt 50 18) (cachedGrid 50 18) base50_18 = true ∧
    basicTree 50 18 base50_18 = true := by
  have h : (initialOK (boxAt 50 18) (cachedGrid 50 18) base50_18 &&
      basicTree 50 18 base50_18) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_18 : Prepared 50 18 := Or.inr ⟨base50_18,init50_18⟩
def base50_19 : Nat := baseWord 50 19
theorem init50_19 : initialOK (boxAt 50 19) (cachedGrid 50 19) base50_19 = true ∧
    basicTree 50 19 base50_19 = true := by
  have h : (initialOK (boxAt 50 19) (cachedGrid 50 19) base50_19 &&
      basicTree 50 19 base50_19) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_19 : Prepared 50 19 := Or.inr ⟨base50_19,init50_19⟩
def base50_20 : Nat := baseWord 50 20
theorem init50_20 : initialOK (boxAt 50 20) (cachedGrid 50 20) base50_20 = true ∧
    basicTree 50 20 base50_20 = true := by
  have h : (initialOK (boxAt 50 20) (cachedGrid 50 20) base50_20 &&
      basicTree 50 20 base50_20) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_20 : Prepared 50 20 := Or.inr ⟨base50_20,init50_20⟩
def base50_21 : Nat := baseWord 50 21
theorem init50_21 : initialOK (boxAt 50 21) (cachedGrid 50 21) base50_21 = true ∧
    basicTree 50 21 base50_21 = true := by
  have h : (initialOK (boxAt 50 21) (cachedGrid 50 21) base50_21 &&
      basicTree 50 21 base50_21) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_21 : Prepared 50 21 := Or.inr ⟨base50_21,init50_21⟩
def base50_22 : Nat := baseWord 50 22
theorem init50_22 : initialOK (boxAt 50 22) (cachedGrid 50 22) base50_22 = true ∧
    basicTree 50 22 base50_22 = true := by
  have h : (initialOK (boxAt 50 22) (cachedGrid 50 22) base50_22 &&
      basicTree 50 22 base50_22) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_22 : Prepared 50 22 := Or.inr ⟨base50_22,init50_22⟩
def base50_23 : Nat := baseWord 50 23
theorem init50_23 : initialOK (boxAt 50 23) (cachedGrid 50 23) base50_23 = true ∧
    basicTree 50 23 base50_23 = true := by
  have h : (initialOK (boxAt 50 23) (cachedGrid 50 23) base50_23 &&
      basicTree 50 23 base50_23) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_23 : Prepared 50 23 := Or.inr ⟨base50_23,init50_23⟩
def base50_24 : Nat := baseWord 50 24
theorem init50_24 : initialOK (boxAt 50 24) (cachedGrid 50 24) base50_24 = true ∧
    basicTree 50 24 base50_24 = true := by
  have h : (initialOK (boxAt 50 24) (cachedGrid 50 24) base50_24 &&
      basicTree 50 24 base50_24) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_24 : Prepared 50 24 := Or.inr ⟨base50_24,init50_24⟩
def base50_25 : Nat := baseWord 50 25
theorem init50_25 : initialOK (boxAt 50 25) (cachedGrid 50 25) base50_25 = true ∧
    basicTree 50 25 base50_25 = true := by
  have h : (initialOK (boxAt 50 25) (cachedGrid 50 25) base50_25 &&
      basicTree 50 25 base50_25) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_25 : Prepared 50 25 := Or.inr ⟨base50_25,init50_25⟩
def base50_26 : Nat := baseWord 50 26
theorem init50_26 : initialOK (boxAt 50 26) (cachedGrid 50 26) base50_26 = true ∧
    basicTree 50 26 base50_26 = true := by
  have h : (initialOK (boxAt 50 26) (cachedGrid 50 26) base50_26 &&
      basicTree 50 26 base50_26) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_26 : Prepared 50 26 := Or.inr ⟨base50_26,init50_26⟩
def base50_27 : Nat := baseWord 50 27
theorem init50_27 : initialOK (boxAt 50 27) (cachedGrid 50 27) base50_27 = true ∧
    basicTree 50 27 base50_27 = true := by
  have h : (initialOK (boxAt 50 27) (cachedGrid 50 27) base50_27 &&
      basicTree 50 27 base50_27) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_27 : Prepared 50 27 := Or.inr ⟨base50_27,init50_27⟩
def base50_28 : Nat := baseWord 50 28
theorem init50_28 : initialOK (boxAt 50 28) (cachedGrid 50 28) base50_28 = true ∧
    basicTree 50 28 base50_28 = true := by
  have h : (initialOK (boxAt 50 28) (cachedGrid 50 28) base50_28 &&
      basicTree 50 28 base50_28) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_28 : Prepared 50 28 := Or.inr ⟨base50_28,init50_28⟩
def base50_29 : Nat := baseWord 50 29
theorem init50_29 : initialOK (boxAt 50 29) (cachedGrid 50 29) base50_29 = true ∧
    basicTree 50 29 base50_29 = true := by
  have h : (initialOK (boxAt 50 29) (cachedGrid 50 29) base50_29 &&
      basicTree 50 29 base50_29) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_29 : Prepared 50 29 := Or.inr ⟨base50_29,init50_29⟩
def base50_30 : Nat := baseWord 50 30
theorem init50_30 : initialOK (boxAt 50 30) (cachedGrid 50 30) base50_30 = true ∧
    basicTree 50 30 base50_30 = true := by
  have h : (initialOK (boxAt 50 30) (cachedGrid 50 30) base50_30 &&
      basicTree 50 30 base50_30) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_30 : Prepared 50 30 := Or.inr ⟨base50_30,init50_30⟩
def base50_31 : Nat := baseWord 50 31
theorem init50_31 : initialOK (boxAt 50 31) (cachedGrid 50 31) base50_31 = true ∧
    basicTree 50 31 base50_31 = true := by
  have h : (initialOK (boxAt 50 31) (cachedGrid 50 31) base50_31 &&
      basicTree 50 31 base50_31) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_31 : Prepared 50 31 := Or.inr ⟨base50_31,init50_31⟩

end Stage8Universal.D512
