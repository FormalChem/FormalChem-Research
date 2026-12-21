import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base32_16 : Nat := baseWord 32 16
theorem init32_16 : initialOK (boxAt 32 16) (cachedGrid 32 16) base32_16 = true ∧
    basicTree 32 16 base32_16 = true := by
  have h : (initialOK (boxAt 32 16) (cachedGrid 32 16) base32_16 &&
      basicTree 32 16 base32_16) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_16 : Prepared 32 16 := Or.inr ⟨base32_16,init32_16⟩
def base32_17 : Nat := baseWord 32 17
theorem init32_17 : initialOK (boxAt 32 17) (cachedGrid 32 17) base32_17 = true ∧
    basicTree 32 17 base32_17 = true := by
  have h : (initialOK (boxAt 32 17) (cachedGrid 32 17) base32_17 &&
      basicTree 32 17 base32_17) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_17 : Prepared 32 17 := Or.inr ⟨base32_17,init32_17⟩
def base32_18 : Nat := baseWord 32 18
theorem init32_18 : initialOK (boxAt 32 18) (cachedGrid 32 18) base32_18 = true ∧
    basicTree 32 18 base32_18 = true := by
  have h : (initialOK (boxAt 32 18) (cachedGrid 32 18) base32_18 &&
      basicTree 32 18 base32_18) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_18 : Prepared 32 18 := Or.inr ⟨base32_18,init32_18⟩
def base32_19 : Nat := baseWord 32 19
theorem init32_19 : initialOK (boxAt 32 19) (cachedGrid 32 19) base32_19 = true ∧
    basicTree 32 19 base32_19 = true := by
  have h : (initialOK (boxAt 32 19) (cachedGrid 32 19) base32_19 &&
      basicTree 32 19 base32_19) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_19 : Prepared 32 19 := Or.inr ⟨base32_19,init32_19⟩
def base32_20 : Nat := baseWord 32 20
theorem init32_20 : initialOK (boxAt 32 20) (cachedGrid 32 20) base32_20 = true ∧
    basicTree 32 20 base32_20 = true := by
  have h : (initialOK (boxAt 32 20) (cachedGrid 32 20) base32_20 &&
      basicTree 32 20 base32_20) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_20 : Prepared 32 20 := Or.inr ⟨base32_20,init32_20⟩
def base32_21 : Nat := baseWord 32 21
theorem init32_21 : initialOK (boxAt 32 21) (cachedGrid 32 21) base32_21 = true ∧
    basicTree 32 21 base32_21 = true := by
  have h : (initialOK (boxAt 32 21) (cachedGrid 32 21) base32_21 &&
      basicTree 32 21 base32_21) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_21 : Prepared 32 21 := Or.inr ⟨base32_21,init32_21⟩
def base32_22 : Nat := baseWord 32 22
theorem init32_22 : initialOK (boxAt 32 22) (cachedGrid 32 22) base32_22 = true ∧
    basicTree 32 22 base32_22 = true := by
  have h : (initialOK (boxAt 32 22) (cachedGrid 32 22) base32_22 &&
      basicTree 32 22 base32_22) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_22 : Prepared 32 22 := Or.inr ⟨base32_22,init32_22⟩
def base32_23 : Nat := baseWord 32 23
theorem init32_23 : initialOK (boxAt 32 23) (cachedGrid 32 23) base32_23 = true ∧
    basicTree 32 23 base32_23 = true := by
  have h : (initialOK (boxAt 32 23) (cachedGrid 32 23) base32_23 &&
      basicTree 32 23 base32_23) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_23 : Prepared 32 23 := Or.inr ⟨base32_23,init32_23⟩
def base32_24 : Nat := baseWord 32 24
theorem init32_24 : initialOK (boxAt 32 24) (cachedGrid 32 24) base32_24 = true ∧
    basicTree 32 24 base32_24 = true := by
  have h : (initialOK (boxAt 32 24) (cachedGrid 32 24) base32_24 &&
      basicTree 32 24 base32_24) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_24 : Prepared 32 24 := Or.inr ⟨base32_24,init32_24⟩
def base32_25 : Nat := baseWord 32 25
theorem init32_25 : initialOK (boxAt 32 25) (cachedGrid 32 25) base32_25 = true ∧
    basicTree 32 25 base32_25 = true := by
  have h : (initialOK (boxAt 32 25) (cachedGrid 32 25) base32_25 &&
      basicTree 32 25 base32_25) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_25 : Prepared 32 25 := Or.inr ⟨base32_25,init32_25⟩
def base32_26 : Nat := baseWord 32 26
theorem init32_26 : initialOK (boxAt 32 26) (cachedGrid 32 26) base32_26 = true ∧
    basicTree 32 26 base32_26 = true := by
  have h : (initialOK (boxAt 32 26) (cachedGrid 32 26) base32_26 &&
      basicTree 32 26 base32_26) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_26 : Prepared 32 26 := Or.inr ⟨base32_26,init32_26⟩
def base32_27 : Nat := baseWord 32 27
theorem init32_27 : initialOK (boxAt 32 27) (cachedGrid 32 27) base32_27 = true ∧
    basicTree 32 27 base32_27 = true := by
  have h : (initialOK (boxAt 32 27) (cachedGrid 32 27) base32_27 &&
      basicTree 32 27 base32_27) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_27 : Prepared 32 27 := Or.inr ⟨base32_27,init32_27⟩
def base32_28 : Nat := baseWord 32 28
theorem init32_28 : initialOK (boxAt 32 28) (cachedGrid 32 28) base32_28 = true ∧
    basicTree 32 28 base32_28 = true := by
  have h : (initialOK (boxAt 32 28) (cachedGrid 32 28) base32_28 &&
      basicTree 32 28 base32_28) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_28 : Prepared 32 28 := Or.inr ⟨base32_28,init32_28⟩
def base32_29 : Nat := baseWord 32 29
theorem init32_29 : initialOK (boxAt 32 29) (cachedGrid 32 29) base32_29 = true ∧
    basicTree 32 29 base32_29 = true := by
  have h : (initialOK (boxAt 32 29) (cachedGrid 32 29) base32_29 &&
      basicTree 32 29 base32_29) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_29 : Prepared 32 29 := Or.inr ⟨base32_29,init32_29⟩
def base32_30 : Nat := baseWord 32 30
theorem init32_30 : initialOK (boxAt 32 30) (cachedGrid 32 30) base32_30 = true ∧
    basicTree 32 30 base32_30 = true := by
  have h : (initialOK (boxAt 32 30) (cachedGrid 32 30) base32_30 &&
      basicTree 32 30 base32_30) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_30 : Prepared 32 30 := Or.inr ⟨base32_30,init32_30⟩
def base32_31 : Nat := baseWord 32 31
theorem init32_31 : initialOK (boxAt 32 31) (cachedGrid 32 31) base32_31 = true ∧
    basicTree 32 31 base32_31 = true := by
  have h : (initialOK (boxAt 32 31) (cachedGrid 32 31) base32_31 &&
      basicTree 32 31 base32_31) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_31 : Prepared 32 31 := Or.inr ⟨base32_31,init32_31⟩

end Stage8Universal.D512
