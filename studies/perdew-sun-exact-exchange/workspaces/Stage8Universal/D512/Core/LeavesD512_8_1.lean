import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_16 : Nat := baseWord 8 16
theorem init8_16 : initialOK (boxAt 8 16) (cachedGrid 8 16) base8_16 = true ∧
    basicTree 8 16 base8_16 = true := by
  have h : (initialOK (boxAt 8 16) (cachedGrid 8 16) base8_16 &&
      basicTree 8 16 base8_16) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_16 : Prepared 8 16 := Or.inr ⟨base8_16,init8_16⟩
def base8_17 : Nat := baseWord 8 17
theorem init8_17 : initialOK (boxAt 8 17) (cachedGrid 8 17) base8_17 = true ∧
    basicTree 8 17 base8_17 = true := by
  have h : (initialOK (boxAt 8 17) (cachedGrid 8 17) base8_17 &&
      basicTree 8 17 base8_17) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_17 : Prepared 8 17 := Or.inr ⟨base8_17,init8_17⟩
def base8_18 : Nat := baseWord 8 18
theorem init8_18 : initialOK (boxAt 8 18) (cachedGrid 8 18) base8_18 = true ∧
    basicTree 8 18 base8_18 = true := by
  have h : (initialOK (boxAt 8 18) (cachedGrid 8 18) base8_18 &&
      basicTree 8 18 base8_18) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_18 : Prepared 8 18 := Or.inr ⟨base8_18,init8_18⟩
def base8_19 : Nat := baseWord 8 19
theorem init8_19 : initialOK (boxAt 8 19) (cachedGrid 8 19) base8_19 = true ∧
    basicTree 8 19 base8_19 = true := by
  have h : (initialOK (boxAt 8 19) (cachedGrid 8 19) base8_19 &&
      basicTree 8 19 base8_19) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_19 : Prepared 8 19 := Or.inr ⟨base8_19,init8_19⟩
def base8_20 : Nat := baseWord 8 20
theorem init8_20 : initialOK (boxAt 8 20) (cachedGrid 8 20) base8_20 = true ∧
    basicTree 8 20 base8_20 = true := by
  have h : (initialOK (boxAt 8 20) (cachedGrid 8 20) base8_20 &&
      basicTree 8 20 base8_20) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_20 : Prepared 8 20 := Or.inr ⟨base8_20,init8_20⟩
def base8_21 : Nat := baseWord 8 21
theorem init8_21 : initialOK (boxAt 8 21) (cachedGrid 8 21) base8_21 = true ∧
    basicTree 8 21 base8_21 = true := by
  have h : (initialOK (boxAt 8 21) (cachedGrid 8 21) base8_21 &&
      basicTree 8 21 base8_21) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_21 : Prepared 8 21 := Or.inr ⟨base8_21,init8_21⟩
def base8_22 : Nat := baseWord 8 22
theorem init8_22 : initialOK (boxAt 8 22) (cachedGrid 8 22) base8_22 = true ∧
    basicTree 8 22 base8_22 = true := by
  have h : (initialOK (boxAt 8 22) (cachedGrid 8 22) base8_22 &&
      basicTree 8 22 base8_22) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_22 : Prepared 8 22 := Or.inr ⟨base8_22,init8_22⟩
def base8_23 : Nat := baseWord 8 23
theorem init8_23 : initialOK (boxAt 8 23) (cachedGrid 8 23) base8_23 = true ∧
    basicTree 8 23 base8_23 = true := by
  have h : (initialOK (boxAt 8 23) (cachedGrid 8 23) base8_23 &&
      basicTree 8 23 base8_23) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_23 : Prepared 8 23 := Or.inr ⟨base8_23,init8_23⟩
def base8_24 : Nat := baseWord 8 24
theorem init8_24 : initialOK (boxAt 8 24) (cachedGrid 8 24) base8_24 = true ∧
    basicTree 8 24 base8_24 = true := by
  have h : (initialOK (boxAt 8 24) (cachedGrid 8 24) base8_24 &&
      basicTree 8 24 base8_24) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_24 : Prepared 8 24 := Or.inr ⟨base8_24,init8_24⟩
def base8_25 : Nat := baseWord 8 25
theorem init8_25 : initialOK (boxAt 8 25) (cachedGrid 8 25) base8_25 = true ∧
    basicTree 8 25 base8_25 = true := by
  have h : (initialOK (boxAt 8 25) (cachedGrid 8 25) base8_25 &&
      basicTree 8 25 base8_25) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_25 : Prepared 8 25 := Or.inr ⟨base8_25,init8_25⟩
def base8_26 : Nat := baseWord 8 26
theorem init8_26 : initialOK (boxAt 8 26) (cachedGrid 8 26) base8_26 = true ∧
    basicTree 8 26 base8_26 = true := by
  have h : (initialOK (boxAt 8 26) (cachedGrid 8 26) base8_26 &&
      basicTree 8 26 base8_26) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_26 : Prepared 8 26 := Or.inr ⟨base8_26,init8_26⟩
def base8_27 : Nat := baseWord 8 27
theorem init8_27 : initialOK (boxAt 8 27) (cachedGrid 8 27) base8_27 = true ∧
    basicTree 8 27 base8_27 = true := by
  have h : (initialOK (boxAt 8 27) (cachedGrid 8 27) base8_27 &&
      basicTree 8 27 base8_27) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_27 : Prepared 8 27 := Or.inr ⟨base8_27,init8_27⟩
def base8_28 : Nat := baseWord 8 28
theorem init8_28 : initialOK (boxAt 8 28) (cachedGrid 8 28) base8_28 = true ∧
    basicTree 8 28 base8_28 = true := by
  have h : (initialOK (boxAt 8 28) (cachedGrid 8 28) base8_28 &&
      basicTree 8 28 base8_28) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_28 : Prepared 8 28 := Or.inr ⟨base8_28,init8_28⟩
def base8_29 : Nat := baseWord 8 29
theorem init8_29 : initialOK (boxAt 8 29) (cachedGrid 8 29) base8_29 = true ∧
    basicTree 8 29 base8_29 = true := by
  have h : (initialOK (boxAt 8 29) (cachedGrid 8 29) base8_29 &&
      basicTree 8 29 base8_29) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_29 : Prepared 8 29 := Or.inr ⟨base8_29,init8_29⟩
def base8_30 : Nat := baseWord 8 30
theorem init8_30 : initialOK (boxAt 8 30) (cachedGrid 8 30) base8_30 = true ∧
    basicTree 8 30 base8_30 = true := by
  have h : (initialOK (boxAt 8 30) (cachedGrid 8 30) base8_30 &&
      basicTree 8 30 base8_30) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_30 : Prepared 8 30 := Or.inr ⟨base8_30,init8_30⟩
def base8_31 : Nat := baseWord 8 31
theorem init8_31 : initialOK (boxAt 8 31) (cachedGrid 8 31) base8_31 = true ∧
    basicTree 8 31 base8_31 = true := by
  have h : (initialOK (boxAt 8 31) (cachedGrid 8 31) base8_31 &&
      basicTree 8 31 base8_31) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_31 : Prepared 8 31 := Or.inr ⟨base8_31,init8_31⟩

end Stage8Universal.D512
