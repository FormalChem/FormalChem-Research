import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base16_16 : Nat := baseWord 16 16
theorem init16_16 : initialOK (boxAt 16 16) (cachedGrid 16 16) base16_16 = true ∧
    basicTree 16 16 base16_16 = true := by
  have h : (initialOK (boxAt 16 16) (cachedGrid 16 16) base16_16 &&
      basicTree 16 16 base16_16) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_16 : Prepared 16 16 := Or.inr ⟨base16_16,init16_16⟩
def base16_17 : Nat := baseWord 16 17
theorem init16_17 : initialOK (boxAt 16 17) (cachedGrid 16 17) base16_17 = true ∧
    basicTree 16 17 base16_17 = true := by
  have h : (initialOK (boxAt 16 17) (cachedGrid 16 17) base16_17 &&
      basicTree 16 17 base16_17) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_17 : Prepared 16 17 := Or.inr ⟨base16_17,init16_17⟩
def base16_18 : Nat := baseWord 16 18
theorem init16_18 : initialOK (boxAt 16 18) (cachedGrid 16 18) base16_18 = true ∧
    basicTree 16 18 base16_18 = true := by
  have h : (initialOK (boxAt 16 18) (cachedGrid 16 18) base16_18 &&
      basicTree 16 18 base16_18) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_18 : Prepared 16 18 := Or.inr ⟨base16_18,init16_18⟩
def base16_19 : Nat := baseWord 16 19
theorem init16_19 : initialOK (boxAt 16 19) (cachedGrid 16 19) base16_19 = true ∧
    basicTree 16 19 base16_19 = true := by
  have h : (initialOK (boxAt 16 19) (cachedGrid 16 19) base16_19 &&
      basicTree 16 19 base16_19) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_19 : Prepared 16 19 := Or.inr ⟨base16_19,init16_19⟩
def base16_20 : Nat := baseWord 16 20
theorem init16_20 : initialOK (boxAt 16 20) (cachedGrid 16 20) base16_20 = true ∧
    basicTree 16 20 base16_20 = true := by
  have h : (initialOK (boxAt 16 20) (cachedGrid 16 20) base16_20 &&
      basicTree 16 20 base16_20) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_20 : Prepared 16 20 := Or.inr ⟨base16_20,init16_20⟩
def base16_21 : Nat := baseWord 16 21
theorem init16_21 : initialOK (boxAt 16 21) (cachedGrid 16 21) base16_21 = true ∧
    basicTree 16 21 base16_21 = true := by
  have h : (initialOK (boxAt 16 21) (cachedGrid 16 21) base16_21 &&
      basicTree 16 21 base16_21) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_21 : Prepared 16 21 := Or.inr ⟨base16_21,init16_21⟩
def base16_22 : Nat := baseWord 16 22
theorem init16_22 : initialOK (boxAt 16 22) (cachedGrid 16 22) base16_22 = true ∧
    basicTree 16 22 base16_22 = true := by
  have h : (initialOK (boxAt 16 22) (cachedGrid 16 22) base16_22 &&
      basicTree 16 22 base16_22) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_22 : Prepared 16 22 := Or.inr ⟨base16_22,init16_22⟩
def base16_23 : Nat := baseWord 16 23
theorem init16_23 : initialOK (boxAt 16 23) (cachedGrid 16 23) base16_23 = true ∧
    basicTree 16 23 base16_23 = true := by
  have h : (initialOK (boxAt 16 23) (cachedGrid 16 23) base16_23 &&
      basicTree 16 23 base16_23) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_23 : Prepared 16 23 := Or.inr ⟨base16_23,init16_23⟩
def base16_24 : Nat := baseWord 16 24
theorem init16_24 : initialOK (boxAt 16 24) (cachedGrid 16 24) base16_24 = true ∧
    basicTree 16 24 base16_24 = true := by
  have h : (initialOK (boxAt 16 24) (cachedGrid 16 24) base16_24 &&
      basicTree 16 24 base16_24) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_24 : Prepared 16 24 := Or.inr ⟨base16_24,init16_24⟩
def base16_25 : Nat := baseWord 16 25
theorem init16_25 : initialOK (boxAt 16 25) (cachedGrid 16 25) base16_25 = true ∧
    basicTree 16 25 base16_25 = true := by
  have h : (initialOK (boxAt 16 25) (cachedGrid 16 25) base16_25 &&
      basicTree 16 25 base16_25) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_25 : Prepared 16 25 := Or.inr ⟨base16_25,init16_25⟩
def base16_26 : Nat := baseWord 16 26
theorem init16_26 : initialOK (boxAt 16 26) (cachedGrid 16 26) base16_26 = true ∧
    basicTree 16 26 base16_26 = true := by
  have h : (initialOK (boxAt 16 26) (cachedGrid 16 26) base16_26 &&
      basicTree 16 26 base16_26) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_26 : Prepared 16 26 := Or.inr ⟨base16_26,init16_26⟩
def base16_27 : Nat := baseWord 16 27
theorem init16_27 : initialOK (boxAt 16 27) (cachedGrid 16 27) base16_27 = true ∧
    basicTree 16 27 base16_27 = true := by
  have h : (initialOK (boxAt 16 27) (cachedGrid 16 27) base16_27 &&
      basicTree 16 27 base16_27) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_27 : Prepared 16 27 := Or.inr ⟨base16_27,init16_27⟩
def base16_28 : Nat := baseWord 16 28
theorem init16_28 : initialOK (boxAt 16 28) (cachedGrid 16 28) base16_28 = true ∧
    basicTree 16 28 base16_28 = true := by
  have h : (initialOK (boxAt 16 28) (cachedGrid 16 28) base16_28 &&
      basicTree 16 28 base16_28) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_28 : Prepared 16 28 := Or.inr ⟨base16_28,init16_28⟩
def base16_29 : Nat := baseWord 16 29
theorem init16_29 : initialOK (boxAt 16 29) (cachedGrid 16 29) base16_29 = true ∧
    basicTree 16 29 base16_29 = true := by
  have h : (initialOK (boxAt 16 29) (cachedGrid 16 29) base16_29 &&
      basicTree 16 29 base16_29) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_29 : Prepared 16 29 := Or.inr ⟨base16_29,init16_29⟩
def base16_30 : Nat := baseWord 16 30
theorem init16_30 : initialOK (boxAt 16 30) (cachedGrid 16 30) base16_30 = true ∧
    basicTree 16 30 base16_30 = true := by
  have h : (initialOK (boxAt 16 30) (cachedGrid 16 30) base16_30 &&
      basicTree 16 30 base16_30) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_30 : Prepared 16 30 := Or.inr ⟨base16_30,init16_30⟩
def base16_31 : Nat := baseWord 16 31
theorem init16_31 : initialOK (boxAt 16 31) (cachedGrid 16 31) base16_31 = true ∧
    basicTree 16 31 base16_31 = true := by
  have h : (initialOK (boxAt 16 31) (cachedGrid 16 31) base16_31 &&
      basicTree 16 31 base16_31) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_31 : Prepared 16 31 := Or.inr ⟨base16_31,init16_31⟩

end Stage8Universal.D512
