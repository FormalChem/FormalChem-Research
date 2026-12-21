import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base20_16 : Nat := baseWord 20 16
theorem init20_16 : initialOK (boxAt 20 16) (cachedGrid 20 16) base20_16 = true ∧
    basicTree 20 16 base20_16 = true := by
  have h : (initialOK (boxAt 20 16) (cachedGrid 20 16) base20_16 &&
      basicTree 20 16 base20_16) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_16 : Prepared 20 16 := Or.inr ⟨base20_16,init20_16⟩
def base20_17 : Nat := baseWord 20 17
theorem init20_17 : initialOK (boxAt 20 17) (cachedGrid 20 17) base20_17 = true ∧
    basicTree 20 17 base20_17 = true := by
  have h : (initialOK (boxAt 20 17) (cachedGrid 20 17) base20_17 &&
      basicTree 20 17 base20_17) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_17 : Prepared 20 17 := Or.inr ⟨base20_17,init20_17⟩
def base20_18 : Nat := baseWord 20 18
theorem init20_18 : initialOK (boxAt 20 18) (cachedGrid 20 18) base20_18 = true ∧
    basicTree 20 18 base20_18 = true := by
  have h : (initialOK (boxAt 20 18) (cachedGrid 20 18) base20_18 &&
      basicTree 20 18 base20_18) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_18 : Prepared 20 18 := Or.inr ⟨base20_18,init20_18⟩
def base20_19 : Nat := baseWord 20 19
theorem init20_19 : initialOK (boxAt 20 19) (cachedGrid 20 19) base20_19 = true ∧
    basicTree 20 19 base20_19 = true := by
  have h : (initialOK (boxAt 20 19) (cachedGrid 20 19) base20_19 &&
      basicTree 20 19 base20_19) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_19 : Prepared 20 19 := Or.inr ⟨base20_19,init20_19⟩
def base20_20 : Nat := baseWord 20 20
theorem init20_20 : initialOK (boxAt 20 20) (cachedGrid 20 20) base20_20 = true ∧
    basicTree 20 20 base20_20 = true := by
  have h : (initialOK (boxAt 20 20) (cachedGrid 20 20) base20_20 &&
      basicTree 20 20 base20_20) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_20 : Prepared 20 20 := Or.inr ⟨base20_20,init20_20⟩
def base20_21 : Nat := baseWord 20 21
theorem init20_21 : initialOK (boxAt 20 21) (cachedGrid 20 21) base20_21 = true ∧
    basicTree 20 21 base20_21 = true := by
  have h : (initialOK (boxAt 20 21) (cachedGrid 20 21) base20_21 &&
      basicTree 20 21 base20_21) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_21 : Prepared 20 21 := Or.inr ⟨base20_21,init20_21⟩
def base20_22 : Nat := baseWord 20 22
theorem init20_22 : initialOK (boxAt 20 22) (cachedGrid 20 22) base20_22 = true ∧
    basicTree 20 22 base20_22 = true := by
  have h : (initialOK (boxAt 20 22) (cachedGrid 20 22) base20_22 &&
      basicTree 20 22 base20_22) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_22 : Prepared 20 22 := Or.inr ⟨base20_22,init20_22⟩
def base20_23 : Nat := baseWord 20 23
theorem init20_23 : initialOK (boxAt 20 23) (cachedGrid 20 23) base20_23 = true ∧
    basicTree 20 23 base20_23 = true := by
  have h : (initialOK (boxAt 20 23) (cachedGrid 20 23) base20_23 &&
      basicTree 20 23 base20_23) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_23 : Prepared 20 23 := Or.inr ⟨base20_23,init20_23⟩
def base20_24 : Nat := baseWord 20 24
theorem init20_24 : initialOK (boxAt 20 24) (cachedGrid 20 24) base20_24 = true ∧
    basicTree 20 24 base20_24 = true := by
  have h : (initialOK (boxAt 20 24) (cachedGrid 20 24) base20_24 &&
      basicTree 20 24 base20_24) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_24 : Prepared 20 24 := Or.inr ⟨base20_24,init20_24⟩
def base20_25 : Nat := baseWord 20 25
theorem init20_25 : initialOK (boxAt 20 25) (cachedGrid 20 25) base20_25 = true ∧
    basicTree 20 25 base20_25 = true := by
  have h : (initialOK (boxAt 20 25) (cachedGrid 20 25) base20_25 &&
      basicTree 20 25 base20_25) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_25 : Prepared 20 25 := Or.inr ⟨base20_25,init20_25⟩
def base20_26 : Nat := baseWord 20 26
theorem init20_26 : initialOK (boxAt 20 26) (cachedGrid 20 26) base20_26 = true ∧
    basicTree 20 26 base20_26 = true := by
  have h : (initialOK (boxAt 20 26) (cachedGrid 20 26) base20_26 &&
      basicTree 20 26 base20_26) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_26 : Prepared 20 26 := Or.inr ⟨base20_26,init20_26⟩
def base20_27 : Nat := baseWord 20 27
theorem init20_27 : initialOK (boxAt 20 27) (cachedGrid 20 27) base20_27 = true ∧
    basicTree 20 27 base20_27 = true := by
  have h : (initialOK (boxAt 20 27) (cachedGrid 20 27) base20_27 &&
      basicTree 20 27 base20_27) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_27 : Prepared 20 27 := Or.inr ⟨base20_27,init20_27⟩
def base20_28 : Nat := baseWord 20 28
theorem init20_28 : initialOK (boxAt 20 28) (cachedGrid 20 28) base20_28 = true ∧
    basicTree 20 28 base20_28 = true := by
  have h : (initialOK (boxAt 20 28) (cachedGrid 20 28) base20_28 &&
      basicTree 20 28 base20_28) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_28 : Prepared 20 28 := Or.inr ⟨base20_28,init20_28⟩
def base20_29 : Nat := baseWord 20 29
theorem init20_29 : initialOK (boxAt 20 29) (cachedGrid 20 29) base20_29 = true ∧
    basicTree 20 29 base20_29 = true := by
  have h : (initialOK (boxAt 20 29) (cachedGrid 20 29) base20_29 &&
      basicTree 20 29 base20_29) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_29 : Prepared 20 29 := Or.inr ⟨base20_29,init20_29⟩
def base20_30 : Nat := baseWord 20 30
theorem init20_30 : initialOK (boxAt 20 30) (cachedGrid 20 30) base20_30 = true ∧
    basicTree 20 30 base20_30 = true := by
  have h : (initialOK (boxAt 20 30) (cachedGrid 20 30) base20_30 &&
      basicTree 20 30 base20_30) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_30 : Prepared 20 30 := Or.inr ⟨base20_30,init20_30⟩
def base20_31 : Nat := baseWord 20 31
theorem init20_31 : initialOK (boxAt 20 31) (cachedGrid 20 31) base20_31 = true ∧
    basicTree 20 31 base20_31 = true := by
  have h : (initialOK (boxAt 20 31) (cachedGrid 20 31) base20_31 &&
      basicTree 20 31 base20_31) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_31 : Prepared 20 31 := Or.inr ⟨base20_31,init20_31⟩

end Stage8Universal.D512
