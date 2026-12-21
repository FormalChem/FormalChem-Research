import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base22_16 : Nat := baseWord 22 16
theorem init22_16 : initialOK (boxAt 22 16) (cachedGrid 22 16) base22_16 = true ∧
    basicTree 22 16 base22_16 = true := by
  have h : (initialOK (boxAt 22 16) (cachedGrid 22 16) base22_16 &&
      basicTree 22 16 base22_16) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_16 : Prepared 22 16 := Or.inr ⟨base22_16,init22_16⟩
def base22_17 : Nat := baseWord 22 17
theorem init22_17 : initialOK (boxAt 22 17) (cachedGrid 22 17) base22_17 = true ∧
    basicTree 22 17 base22_17 = true := by
  have h : (initialOK (boxAt 22 17) (cachedGrid 22 17) base22_17 &&
      basicTree 22 17 base22_17) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_17 : Prepared 22 17 := Or.inr ⟨base22_17,init22_17⟩
def base22_18 : Nat := baseWord 22 18
theorem init22_18 : initialOK (boxAt 22 18) (cachedGrid 22 18) base22_18 = true ∧
    basicTree 22 18 base22_18 = true := by
  have h : (initialOK (boxAt 22 18) (cachedGrid 22 18) base22_18 &&
      basicTree 22 18 base22_18) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_18 : Prepared 22 18 := Or.inr ⟨base22_18,init22_18⟩
def base22_19 : Nat := baseWord 22 19
theorem init22_19 : initialOK (boxAt 22 19) (cachedGrid 22 19) base22_19 = true ∧
    basicTree 22 19 base22_19 = true := by
  have h : (initialOK (boxAt 22 19) (cachedGrid 22 19) base22_19 &&
      basicTree 22 19 base22_19) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_19 : Prepared 22 19 := Or.inr ⟨base22_19,init22_19⟩
def base22_20 : Nat := baseWord 22 20
theorem init22_20 : initialOK (boxAt 22 20) (cachedGrid 22 20) base22_20 = true ∧
    basicTree 22 20 base22_20 = true := by
  have h : (initialOK (boxAt 22 20) (cachedGrid 22 20) base22_20 &&
      basicTree 22 20 base22_20) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_20 : Prepared 22 20 := Or.inr ⟨base22_20,init22_20⟩
def base22_21 : Nat := baseWord 22 21
theorem init22_21 : initialOK (boxAt 22 21) (cachedGrid 22 21) base22_21 = true ∧
    basicTree 22 21 base22_21 = true := by
  have h : (initialOK (boxAt 22 21) (cachedGrid 22 21) base22_21 &&
      basicTree 22 21 base22_21) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_21 : Prepared 22 21 := Or.inr ⟨base22_21,init22_21⟩
def base22_22 : Nat := baseWord 22 22
theorem init22_22 : initialOK (boxAt 22 22) (cachedGrid 22 22) base22_22 = true ∧
    basicTree 22 22 base22_22 = true := by
  have h : (initialOK (boxAt 22 22) (cachedGrid 22 22) base22_22 &&
      basicTree 22 22 base22_22) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_22 : Prepared 22 22 := Or.inr ⟨base22_22,init22_22⟩
def base22_23 : Nat := baseWord 22 23
theorem init22_23 : initialOK (boxAt 22 23) (cachedGrid 22 23) base22_23 = true ∧
    basicTree 22 23 base22_23 = true := by
  have h : (initialOK (boxAt 22 23) (cachedGrid 22 23) base22_23 &&
      basicTree 22 23 base22_23) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_23 : Prepared 22 23 := Or.inr ⟨base22_23,init22_23⟩
def base22_24 : Nat := baseWord 22 24
theorem init22_24 : initialOK (boxAt 22 24) (cachedGrid 22 24) base22_24 = true ∧
    basicTree 22 24 base22_24 = true := by
  have h : (initialOK (boxAt 22 24) (cachedGrid 22 24) base22_24 &&
      basicTree 22 24 base22_24) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_24 : Prepared 22 24 := Or.inr ⟨base22_24,init22_24⟩
def base22_25 : Nat := baseWord 22 25
theorem init22_25 : initialOK (boxAt 22 25) (cachedGrid 22 25) base22_25 = true ∧
    basicTree 22 25 base22_25 = true := by
  have h : (initialOK (boxAt 22 25) (cachedGrid 22 25) base22_25 &&
      basicTree 22 25 base22_25) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_25 : Prepared 22 25 := Or.inr ⟨base22_25,init22_25⟩
def base22_26 : Nat := baseWord 22 26
theorem init22_26 : initialOK (boxAt 22 26) (cachedGrid 22 26) base22_26 = true ∧
    basicTree 22 26 base22_26 = true := by
  have h : (initialOK (boxAt 22 26) (cachedGrid 22 26) base22_26 &&
      basicTree 22 26 base22_26) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_26 : Prepared 22 26 := Or.inr ⟨base22_26,init22_26⟩
def base22_27 : Nat := baseWord 22 27
theorem init22_27 : initialOK (boxAt 22 27) (cachedGrid 22 27) base22_27 = true ∧
    basicTree 22 27 base22_27 = true := by
  have h : (initialOK (boxAt 22 27) (cachedGrid 22 27) base22_27 &&
      basicTree 22 27 base22_27) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_27 : Prepared 22 27 := Or.inr ⟨base22_27,init22_27⟩
def base22_28 : Nat := baseWord 22 28
theorem init22_28 : initialOK (boxAt 22 28) (cachedGrid 22 28) base22_28 = true ∧
    basicTree 22 28 base22_28 = true := by
  have h : (initialOK (boxAt 22 28) (cachedGrid 22 28) base22_28 &&
      basicTree 22 28 base22_28) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_28 : Prepared 22 28 := Or.inr ⟨base22_28,init22_28⟩
def base22_29 : Nat := baseWord 22 29
theorem init22_29 : initialOK (boxAt 22 29) (cachedGrid 22 29) base22_29 = true ∧
    basicTree 22 29 base22_29 = true := by
  have h : (initialOK (boxAt 22 29) (cachedGrid 22 29) base22_29 &&
      basicTree 22 29 base22_29) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_29 : Prepared 22 29 := Or.inr ⟨base22_29,init22_29⟩
def base22_30 : Nat := baseWord 22 30
theorem init22_30 : initialOK (boxAt 22 30) (cachedGrid 22 30) base22_30 = true ∧
    basicTree 22 30 base22_30 = true := by
  have h : (initialOK (boxAt 22 30) (cachedGrid 22 30) base22_30 &&
      basicTree 22 30 base22_30) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_30 : Prepared 22 30 := Or.inr ⟨base22_30,init22_30⟩
def base22_31 : Nat := baseWord 22 31
theorem init22_31 : initialOK (boxAt 22 31) (cachedGrid 22 31) base22_31 = true ∧
    basicTree 22 31 base22_31 = true := by
  have h : (initialOK (boxAt 22 31) (cachedGrid 22 31) base22_31 &&
      basicTree 22 31 base22_31) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_31 : Prepared 22 31 := Or.inr ⟨base22_31,init22_31⟩

end Stage8Universal.D512
