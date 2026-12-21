import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base60_16 : Nat := baseWord 60 16
theorem init60_16 : initialOK (boxAt 60 16) (cachedGrid 60 16) base60_16 = true ∧
    basicTree 60 16 base60_16 = true := by
  have h : (initialOK (boxAt 60 16) (cachedGrid 60 16) base60_16 &&
      basicTree 60 16 base60_16) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_16 : Prepared 60 16 := Or.inr ⟨base60_16,init60_16⟩
def base60_17 : Nat := baseWord 60 17
theorem init60_17 : initialOK (boxAt 60 17) (cachedGrid 60 17) base60_17 = true ∧
    basicTree 60 17 base60_17 = true := by
  have h : (initialOK (boxAt 60 17) (cachedGrid 60 17) base60_17 &&
      basicTree 60 17 base60_17) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_17 : Prepared 60 17 := Or.inr ⟨base60_17,init60_17⟩
def base60_18 : Nat := baseWord 60 18
theorem init60_18 : initialOK (boxAt 60 18) (cachedGrid 60 18) base60_18 = true ∧
    basicTree 60 18 base60_18 = true := by
  have h : (initialOK (boxAt 60 18) (cachedGrid 60 18) base60_18 &&
      basicTree 60 18 base60_18) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_18 : Prepared 60 18 := Or.inr ⟨base60_18,init60_18⟩
def base60_19 : Nat := baseWord 60 19
theorem init60_19 : initialOK (boxAt 60 19) (cachedGrid 60 19) base60_19 = true ∧
    basicTree 60 19 base60_19 = true := by
  have h : (initialOK (boxAt 60 19) (cachedGrid 60 19) base60_19 &&
      basicTree 60 19 base60_19) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_19 : Prepared 60 19 := Or.inr ⟨base60_19,init60_19⟩
def base60_20 : Nat := baseWord 60 20
theorem init60_20 : initialOK (boxAt 60 20) (cachedGrid 60 20) base60_20 = true ∧
    basicTree 60 20 base60_20 = true := by
  have h : (initialOK (boxAt 60 20) (cachedGrid 60 20) base60_20 &&
      basicTree 60 20 base60_20) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_20 : Prepared 60 20 := Or.inr ⟨base60_20,init60_20⟩
def base60_21 : Nat := baseWord 60 21
theorem init60_21 : initialOK (boxAt 60 21) (cachedGrid 60 21) base60_21 = true ∧
    basicTree 60 21 base60_21 = true := by
  have h : (initialOK (boxAt 60 21) (cachedGrid 60 21) base60_21 &&
      basicTree 60 21 base60_21) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_21 : Prepared 60 21 := Or.inr ⟨base60_21,init60_21⟩
def base60_22 : Nat := baseWord 60 22
theorem init60_22 : initialOK (boxAt 60 22) (cachedGrid 60 22) base60_22 = true ∧
    basicTree 60 22 base60_22 = true := by
  have h : (initialOK (boxAt 60 22) (cachedGrid 60 22) base60_22 &&
      basicTree 60 22 base60_22) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_22 : Prepared 60 22 := Or.inr ⟨base60_22,init60_22⟩
def base60_23 : Nat := baseWord 60 23
theorem init60_23 : initialOK (boxAt 60 23) (cachedGrid 60 23) base60_23 = true ∧
    basicTree 60 23 base60_23 = true := by
  have h : (initialOK (boxAt 60 23) (cachedGrid 60 23) base60_23 &&
      basicTree 60 23 base60_23) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_23 : Prepared 60 23 := Or.inr ⟨base60_23,init60_23⟩
def base60_24 : Nat := baseWord 60 24
theorem init60_24 : initialOK (boxAt 60 24) (cachedGrid 60 24) base60_24 = true ∧
    basicTree 60 24 base60_24 = true := by
  have h : (initialOK (boxAt 60 24) (cachedGrid 60 24) base60_24 &&
      basicTree 60 24 base60_24) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_24 : Prepared 60 24 := Or.inr ⟨base60_24,init60_24⟩
def base60_25 : Nat := baseWord 60 25
theorem init60_25 : initialOK (boxAt 60 25) (cachedGrid 60 25) base60_25 = true ∧
    basicTree 60 25 base60_25 = true := by
  have h : (initialOK (boxAt 60 25) (cachedGrid 60 25) base60_25 &&
      basicTree 60 25 base60_25) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_25 : Prepared 60 25 := Or.inr ⟨base60_25,init60_25⟩
def base60_26 : Nat := baseWord 60 26
theorem init60_26 : initialOK (boxAt 60 26) (cachedGrid 60 26) base60_26 = true ∧
    basicTree 60 26 base60_26 = true := by
  have h : (initialOK (boxAt 60 26) (cachedGrid 60 26) base60_26 &&
      basicTree 60 26 base60_26) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_26 : Prepared 60 26 := Or.inr ⟨base60_26,init60_26⟩
def base60_27 : Nat := baseWord 60 27
theorem init60_27 : initialOK (boxAt 60 27) (cachedGrid 60 27) base60_27 = true ∧
    basicTree 60 27 base60_27 = true := by
  have h : (initialOK (boxAt 60 27) (cachedGrid 60 27) base60_27 &&
      basicTree 60 27 base60_27) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_27 : Prepared 60 27 := Or.inr ⟨base60_27,init60_27⟩
def base60_28 : Nat := baseWord 60 28
theorem init60_28 : initialOK (boxAt 60 28) (cachedGrid 60 28) base60_28 = true ∧
    basicTree 60 28 base60_28 = true := by
  have h : (initialOK (boxAt 60 28) (cachedGrid 60 28) base60_28 &&
      basicTree 60 28 base60_28) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_28 : Prepared 60 28 := Or.inr ⟨base60_28,init60_28⟩
def base60_29 : Nat := baseWord 60 29
theorem init60_29 : initialOK (boxAt 60 29) (cachedGrid 60 29) base60_29 = true ∧
    basicTree 60 29 base60_29 = true := by
  have h : (initialOK (boxAt 60 29) (cachedGrid 60 29) base60_29 &&
      basicTree 60 29 base60_29) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_29 : Prepared 60 29 := Or.inr ⟨base60_29,init60_29⟩
def base60_30 : Nat := baseWord 60 30
theorem init60_30 : initialOK (boxAt 60 30) (cachedGrid 60 30) base60_30 = true ∧
    basicTree 60 30 base60_30 = true := by
  have h : (initialOK (boxAt 60 30) (cachedGrid 60 30) base60_30 &&
      basicTree 60 30 base60_30) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_30 : Prepared 60 30 := Or.inr ⟨base60_30,init60_30⟩
def base60_31 : Nat := baseWord 60 31
theorem init60_31 : initialOK (boxAt 60 31) (cachedGrid 60 31) base60_31 = true ∧
    basicTree 60 31 base60_31 = true := by
  have h : (initialOK (boxAt 60 31) (cachedGrid 60 31) base60_31 &&
      basicTree 60 31 base60_31) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_31 : Prepared 60 31 := Or.inr ⟨base60_31,init60_31⟩

end Stage8Universal.D512
