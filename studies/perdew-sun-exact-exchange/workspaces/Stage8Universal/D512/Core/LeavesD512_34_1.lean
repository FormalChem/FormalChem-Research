import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base34_16 : Nat := baseWord 34 16
theorem init34_16 : initialOK (boxAt 34 16) (cachedGrid 34 16) base34_16 = true ∧
    basicTree 34 16 base34_16 = true := by
  have h : (initialOK (boxAt 34 16) (cachedGrid 34 16) base34_16 &&
      basicTree 34 16 base34_16) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_16 : Prepared 34 16 := Or.inr ⟨base34_16,init34_16⟩
def base34_17 : Nat := baseWord 34 17
theorem init34_17 : initialOK (boxAt 34 17) (cachedGrid 34 17) base34_17 = true ∧
    basicTree 34 17 base34_17 = true := by
  have h : (initialOK (boxAt 34 17) (cachedGrid 34 17) base34_17 &&
      basicTree 34 17 base34_17) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_17 : Prepared 34 17 := Or.inr ⟨base34_17,init34_17⟩
def base34_18 : Nat := baseWord 34 18
theorem init34_18 : initialOK (boxAt 34 18) (cachedGrid 34 18) base34_18 = true ∧
    basicTree 34 18 base34_18 = true := by
  have h : (initialOK (boxAt 34 18) (cachedGrid 34 18) base34_18 &&
      basicTree 34 18 base34_18) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_18 : Prepared 34 18 := Or.inr ⟨base34_18,init34_18⟩
def base34_19 : Nat := baseWord 34 19
theorem init34_19 : initialOK (boxAt 34 19) (cachedGrid 34 19) base34_19 = true ∧
    basicTree 34 19 base34_19 = true := by
  have h : (initialOK (boxAt 34 19) (cachedGrid 34 19) base34_19 &&
      basicTree 34 19 base34_19) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_19 : Prepared 34 19 := Or.inr ⟨base34_19,init34_19⟩
def base34_20 : Nat := baseWord 34 20
theorem init34_20 : initialOK (boxAt 34 20) (cachedGrid 34 20) base34_20 = true ∧
    basicTree 34 20 base34_20 = true := by
  have h : (initialOK (boxAt 34 20) (cachedGrid 34 20) base34_20 &&
      basicTree 34 20 base34_20) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_20 : Prepared 34 20 := Or.inr ⟨base34_20,init34_20⟩
def base34_21 : Nat := baseWord 34 21
theorem init34_21 : initialOK (boxAt 34 21) (cachedGrid 34 21) base34_21 = true ∧
    basicTree 34 21 base34_21 = true := by
  have h : (initialOK (boxAt 34 21) (cachedGrid 34 21) base34_21 &&
      basicTree 34 21 base34_21) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_21 : Prepared 34 21 := Or.inr ⟨base34_21,init34_21⟩
def base34_22 : Nat := baseWord 34 22
theorem init34_22 : initialOK (boxAt 34 22) (cachedGrid 34 22) base34_22 = true ∧
    basicTree 34 22 base34_22 = true := by
  have h : (initialOK (boxAt 34 22) (cachedGrid 34 22) base34_22 &&
      basicTree 34 22 base34_22) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_22 : Prepared 34 22 := Or.inr ⟨base34_22,init34_22⟩
def base34_23 : Nat := baseWord 34 23
theorem init34_23 : initialOK (boxAt 34 23) (cachedGrid 34 23) base34_23 = true ∧
    basicTree 34 23 base34_23 = true := by
  have h : (initialOK (boxAt 34 23) (cachedGrid 34 23) base34_23 &&
      basicTree 34 23 base34_23) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_23 : Prepared 34 23 := Or.inr ⟨base34_23,init34_23⟩
def base34_24 : Nat := baseWord 34 24
theorem init34_24 : initialOK (boxAt 34 24) (cachedGrid 34 24) base34_24 = true ∧
    basicTree 34 24 base34_24 = true := by
  have h : (initialOK (boxAt 34 24) (cachedGrid 34 24) base34_24 &&
      basicTree 34 24 base34_24) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_24 : Prepared 34 24 := Or.inr ⟨base34_24,init34_24⟩
def base34_25 : Nat := baseWord 34 25
theorem init34_25 : initialOK (boxAt 34 25) (cachedGrid 34 25) base34_25 = true ∧
    basicTree 34 25 base34_25 = true := by
  have h : (initialOK (boxAt 34 25) (cachedGrid 34 25) base34_25 &&
      basicTree 34 25 base34_25) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_25 : Prepared 34 25 := Or.inr ⟨base34_25,init34_25⟩
def base34_26 : Nat := baseWord 34 26
theorem init34_26 : initialOK (boxAt 34 26) (cachedGrid 34 26) base34_26 = true ∧
    basicTree 34 26 base34_26 = true := by
  have h : (initialOK (boxAt 34 26) (cachedGrid 34 26) base34_26 &&
      basicTree 34 26 base34_26) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_26 : Prepared 34 26 := Or.inr ⟨base34_26,init34_26⟩
def base34_27 : Nat := baseWord 34 27
theorem init34_27 : initialOK (boxAt 34 27) (cachedGrid 34 27) base34_27 = true ∧
    basicTree 34 27 base34_27 = true := by
  have h : (initialOK (boxAt 34 27) (cachedGrid 34 27) base34_27 &&
      basicTree 34 27 base34_27) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_27 : Prepared 34 27 := Or.inr ⟨base34_27,init34_27⟩
def base34_28 : Nat := baseWord 34 28
theorem init34_28 : initialOK (boxAt 34 28) (cachedGrid 34 28) base34_28 = true ∧
    basicTree 34 28 base34_28 = true := by
  have h : (initialOK (boxAt 34 28) (cachedGrid 34 28) base34_28 &&
      basicTree 34 28 base34_28) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_28 : Prepared 34 28 := Or.inr ⟨base34_28,init34_28⟩
def base34_29 : Nat := baseWord 34 29
theorem init34_29 : initialOK (boxAt 34 29) (cachedGrid 34 29) base34_29 = true ∧
    basicTree 34 29 base34_29 = true := by
  have h : (initialOK (boxAt 34 29) (cachedGrid 34 29) base34_29 &&
      basicTree 34 29 base34_29) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_29 : Prepared 34 29 := Or.inr ⟨base34_29,init34_29⟩
def base34_30 : Nat := baseWord 34 30
theorem init34_30 : initialOK (boxAt 34 30) (cachedGrid 34 30) base34_30 = true ∧
    basicTree 34 30 base34_30 = true := by
  have h : (initialOK (boxAt 34 30) (cachedGrid 34 30) base34_30 &&
      basicTree 34 30 base34_30) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_30 : Prepared 34 30 := Or.inr ⟨base34_30,init34_30⟩
def base34_31 : Nat := baseWord 34 31
theorem init34_31 : initialOK (boxAt 34 31) (cachedGrid 34 31) base34_31 = true ∧
    basicTree 34 31 base34_31 = true := by
  have h : (initialOK (boxAt 34 31) (cachedGrid 34 31) base34_31 &&
      basicTree 34 31 base34_31) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_31 : Prepared 34 31 := Or.inr ⟨base34_31,init34_31⟩

end Stage8Universal.D512
