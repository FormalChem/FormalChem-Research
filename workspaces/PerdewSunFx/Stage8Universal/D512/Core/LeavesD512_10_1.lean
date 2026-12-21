import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_16 : Nat := baseWord 10 16
theorem init10_16 : initialOK (boxAt 10 16) (cachedGrid 10 16) base10_16 = true ∧
    basicTree 10 16 base10_16 = true := by
  have h : (initialOK (boxAt 10 16) (cachedGrid 10 16) base10_16 &&
      basicTree 10 16 base10_16) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_16 : Prepared 10 16 := Or.inr ⟨base10_16,init10_16⟩
def base10_17 : Nat := baseWord 10 17
theorem init10_17 : initialOK (boxAt 10 17) (cachedGrid 10 17) base10_17 = true ∧
    basicTree 10 17 base10_17 = true := by
  have h : (initialOK (boxAt 10 17) (cachedGrid 10 17) base10_17 &&
      basicTree 10 17 base10_17) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_17 : Prepared 10 17 := Or.inr ⟨base10_17,init10_17⟩
def base10_18 : Nat := baseWord 10 18
theorem init10_18 : initialOK (boxAt 10 18) (cachedGrid 10 18) base10_18 = true ∧
    basicTree 10 18 base10_18 = true := by
  have h : (initialOK (boxAt 10 18) (cachedGrid 10 18) base10_18 &&
      basicTree 10 18 base10_18) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_18 : Prepared 10 18 := Or.inr ⟨base10_18,init10_18⟩
def base10_19 : Nat := baseWord 10 19
theorem init10_19 : initialOK (boxAt 10 19) (cachedGrid 10 19) base10_19 = true ∧
    basicTree 10 19 base10_19 = true := by
  have h : (initialOK (boxAt 10 19) (cachedGrid 10 19) base10_19 &&
      basicTree 10 19 base10_19) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_19 : Prepared 10 19 := Or.inr ⟨base10_19,init10_19⟩
def base10_20 : Nat := baseWord 10 20
theorem init10_20 : initialOK (boxAt 10 20) (cachedGrid 10 20) base10_20 = true ∧
    basicTree 10 20 base10_20 = true := by
  have h : (initialOK (boxAt 10 20) (cachedGrid 10 20) base10_20 &&
      basicTree 10 20 base10_20) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_20 : Prepared 10 20 := Or.inr ⟨base10_20,init10_20⟩
def base10_21 : Nat := baseWord 10 21
theorem init10_21 : initialOK (boxAt 10 21) (cachedGrid 10 21) base10_21 = true ∧
    basicTree 10 21 base10_21 = true := by
  have h : (initialOK (boxAt 10 21) (cachedGrid 10 21) base10_21 &&
      basicTree 10 21 base10_21) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_21 : Prepared 10 21 := Or.inr ⟨base10_21,init10_21⟩
def base10_22 : Nat := baseWord 10 22
theorem init10_22 : initialOK (boxAt 10 22) (cachedGrid 10 22) base10_22 = true ∧
    basicTree 10 22 base10_22 = true := by
  have h : (initialOK (boxAt 10 22) (cachedGrid 10 22) base10_22 &&
      basicTree 10 22 base10_22) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_22 : Prepared 10 22 := Or.inr ⟨base10_22,init10_22⟩
def base10_23 : Nat := baseWord 10 23
theorem init10_23 : initialOK (boxAt 10 23) (cachedGrid 10 23) base10_23 = true ∧
    basicTree 10 23 base10_23 = true := by
  have h : (initialOK (boxAt 10 23) (cachedGrid 10 23) base10_23 &&
      basicTree 10 23 base10_23) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_23 : Prepared 10 23 := Or.inr ⟨base10_23,init10_23⟩
def base10_24 : Nat := baseWord 10 24
theorem init10_24 : initialOK (boxAt 10 24) (cachedGrid 10 24) base10_24 = true ∧
    basicTree 10 24 base10_24 = true := by
  have h : (initialOK (boxAt 10 24) (cachedGrid 10 24) base10_24 &&
      basicTree 10 24 base10_24) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_24 : Prepared 10 24 := Or.inr ⟨base10_24,init10_24⟩
def base10_25 : Nat := baseWord 10 25
theorem init10_25 : initialOK (boxAt 10 25) (cachedGrid 10 25) base10_25 = true ∧
    basicTree 10 25 base10_25 = true := by
  have h : (initialOK (boxAt 10 25) (cachedGrid 10 25) base10_25 &&
      basicTree 10 25 base10_25) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_25 : Prepared 10 25 := Or.inr ⟨base10_25,init10_25⟩
def base10_26 : Nat := baseWord 10 26
theorem init10_26 : initialOK (boxAt 10 26) (cachedGrid 10 26) base10_26 = true ∧
    basicTree 10 26 base10_26 = true := by
  have h : (initialOK (boxAt 10 26) (cachedGrid 10 26) base10_26 &&
      basicTree 10 26 base10_26) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_26 : Prepared 10 26 := Or.inr ⟨base10_26,init10_26⟩
def base10_27 : Nat := baseWord 10 27
theorem init10_27 : initialOK (boxAt 10 27) (cachedGrid 10 27) base10_27 = true ∧
    basicTree 10 27 base10_27 = true := by
  have h : (initialOK (boxAt 10 27) (cachedGrid 10 27) base10_27 &&
      basicTree 10 27 base10_27) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_27 : Prepared 10 27 := Or.inr ⟨base10_27,init10_27⟩
def base10_28 : Nat := baseWord 10 28
theorem init10_28 : initialOK (boxAt 10 28) (cachedGrid 10 28) base10_28 = true ∧
    basicTree 10 28 base10_28 = true := by
  have h : (initialOK (boxAt 10 28) (cachedGrid 10 28) base10_28 &&
      basicTree 10 28 base10_28) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_28 : Prepared 10 28 := Or.inr ⟨base10_28,init10_28⟩
def base10_29 : Nat := baseWord 10 29
theorem init10_29 : initialOK (boxAt 10 29) (cachedGrid 10 29) base10_29 = true ∧
    basicTree 10 29 base10_29 = true := by
  have h : (initialOK (boxAt 10 29) (cachedGrid 10 29) base10_29 &&
      basicTree 10 29 base10_29) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_29 : Prepared 10 29 := Or.inr ⟨base10_29,init10_29⟩
def base10_30 : Nat := baseWord 10 30
theorem init10_30 : initialOK (boxAt 10 30) (cachedGrid 10 30) base10_30 = true ∧
    basicTree 10 30 base10_30 = true := by
  have h : (initialOK (boxAt 10 30) (cachedGrid 10 30) base10_30 &&
      basicTree 10 30 base10_30) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_30 : Prepared 10 30 := Or.inr ⟨base10_30,init10_30⟩
def base10_31 : Nat := baseWord 10 31
theorem init10_31 : initialOK (boxAt 10 31) (cachedGrid 10 31) base10_31 = true ∧
    basicTree 10 31 base10_31 = true := by
  have h : (initialOK (boxAt 10 31) (cachedGrid 10 31) base10_31 &&
      basicTree 10 31 base10_31) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_31 : Prepared 10 31 := Or.inr ⟨base10_31,init10_31⟩

end Stage8Universal.D512
