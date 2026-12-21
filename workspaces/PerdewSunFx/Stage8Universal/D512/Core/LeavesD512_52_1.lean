import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base52_16 : Nat := baseWord 52 16
theorem init52_16 : initialOK (boxAt 52 16) (cachedGrid 52 16) base52_16 = true ∧
    basicTree 52 16 base52_16 = true := by
  have h : (initialOK (boxAt 52 16) (cachedGrid 52 16) base52_16 &&
      basicTree 52 16 base52_16) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_16 : Prepared 52 16 := Or.inr ⟨base52_16,init52_16⟩
def base52_17 : Nat := baseWord 52 17
theorem init52_17 : initialOK (boxAt 52 17) (cachedGrid 52 17) base52_17 = true ∧
    basicTree 52 17 base52_17 = true := by
  have h : (initialOK (boxAt 52 17) (cachedGrid 52 17) base52_17 &&
      basicTree 52 17 base52_17) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_17 : Prepared 52 17 := Or.inr ⟨base52_17,init52_17⟩
def base52_18 : Nat := baseWord 52 18
theorem init52_18 : initialOK (boxAt 52 18) (cachedGrid 52 18) base52_18 = true ∧
    basicTree 52 18 base52_18 = true := by
  have h : (initialOK (boxAt 52 18) (cachedGrid 52 18) base52_18 &&
      basicTree 52 18 base52_18) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_18 : Prepared 52 18 := Or.inr ⟨base52_18,init52_18⟩
def base52_19 : Nat := baseWord 52 19
theorem init52_19 : initialOK (boxAt 52 19) (cachedGrid 52 19) base52_19 = true ∧
    basicTree 52 19 base52_19 = true := by
  have h : (initialOK (boxAt 52 19) (cachedGrid 52 19) base52_19 &&
      basicTree 52 19 base52_19) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_19 : Prepared 52 19 := Or.inr ⟨base52_19,init52_19⟩
def base52_20 : Nat := baseWord 52 20
theorem init52_20 : initialOK (boxAt 52 20) (cachedGrid 52 20) base52_20 = true ∧
    basicTree 52 20 base52_20 = true := by
  have h : (initialOK (boxAt 52 20) (cachedGrid 52 20) base52_20 &&
      basicTree 52 20 base52_20) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_20 : Prepared 52 20 := Or.inr ⟨base52_20,init52_20⟩
def base52_21 : Nat := baseWord 52 21
theorem init52_21 : initialOK (boxAt 52 21) (cachedGrid 52 21) base52_21 = true ∧
    basicTree 52 21 base52_21 = true := by
  have h : (initialOK (boxAt 52 21) (cachedGrid 52 21) base52_21 &&
      basicTree 52 21 base52_21) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_21 : Prepared 52 21 := Or.inr ⟨base52_21,init52_21⟩
def base52_22 : Nat := baseWord 52 22
theorem init52_22 : initialOK (boxAt 52 22) (cachedGrid 52 22) base52_22 = true ∧
    basicTree 52 22 base52_22 = true := by
  have h : (initialOK (boxAt 52 22) (cachedGrid 52 22) base52_22 &&
      basicTree 52 22 base52_22) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_22 : Prepared 52 22 := Or.inr ⟨base52_22,init52_22⟩
def base52_23 : Nat := baseWord 52 23
theorem init52_23 : initialOK (boxAt 52 23) (cachedGrid 52 23) base52_23 = true ∧
    basicTree 52 23 base52_23 = true := by
  have h : (initialOK (boxAt 52 23) (cachedGrid 52 23) base52_23 &&
      basicTree 52 23 base52_23) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_23 : Prepared 52 23 := Or.inr ⟨base52_23,init52_23⟩
def base52_24 : Nat := baseWord 52 24
theorem init52_24 : initialOK (boxAt 52 24) (cachedGrid 52 24) base52_24 = true ∧
    basicTree 52 24 base52_24 = true := by
  have h : (initialOK (boxAt 52 24) (cachedGrid 52 24) base52_24 &&
      basicTree 52 24 base52_24) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_24 : Prepared 52 24 := Or.inr ⟨base52_24,init52_24⟩
def base52_25 : Nat := baseWord 52 25
theorem init52_25 : initialOK (boxAt 52 25) (cachedGrid 52 25) base52_25 = true ∧
    basicTree 52 25 base52_25 = true := by
  have h : (initialOK (boxAt 52 25) (cachedGrid 52 25) base52_25 &&
      basicTree 52 25 base52_25) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_25 : Prepared 52 25 := Or.inr ⟨base52_25,init52_25⟩
def base52_26 : Nat := baseWord 52 26
theorem init52_26 : initialOK (boxAt 52 26) (cachedGrid 52 26) base52_26 = true ∧
    basicTree 52 26 base52_26 = true := by
  have h : (initialOK (boxAt 52 26) (cachedGrid 52 26) base52_26 &&
      basicTree 52 26 base52_26) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_26 : Prepared 52 26 := Or.inr ⟨base52_26,init52_26⟩
def base52_27 : Nat := baseWord 52 27
theorem init52_27 : initialOK (boxAt 52 27) (cachedGrid 52 27) base52_27 = true ∧
    basicTree 52 27 base52_27 = true := by
  have h : (initialOK (boxAt 52 27) (cachedGrid 52 27) base52_27 &&
      basicTree 52 27 base52_27) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_27 : Prepared 52 27 := Or.inr ⟨base52_27,init52_27⟩
def base52_28 : Nat := baseWord 52 28
theorem init52_28 : initialOK (boxAt 52 28) (cachedGrid 52 28) base52_28 = true ∧
    basicTree 52 28 base52_28 = true := by
  have h : (initialOK (boxAt 52 28) (cachedGrid 52 28) base52_28 &&
      basicTree 52 28 base52_28) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_28 : Prepared 52 28 := Or.inr ⟨base52_28,init52_28⟩
def base52_29 : Nat := baseWord 52 29
theorem init52_29 : initialOK (boxAt 52 29) (cachedGrid 52 29) base52_29 = true ∧
    basicTree 52 29 base52_29 = true := by
  have h : (initialOK (boxAt 52 29) (cachedGrid 52 29) base52_29 &&
      basicTree 52 29 base52_29) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_29 : Prepared 52 29 := Or.inr ⟨base52_29,init52_29⟩
def base52_30 : Nat := baseWord 52 30
theorem init52_30 : initialOK (boxAt 52 30) (cachedGrid 52 30) base52_30 = true ∧
    basicTree 52 30 base52_30 = true := by
  have h : (initialOK (boxAt 52 30) (cachedGrid 52 30) base52_30 &&
      basicTree 52 30 base52_30) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_30 : Prepared 52 30 := Or.inr ⟨base52_30,init52_30⟩
def base52_31 : Nat := baseWord 52 31
theorem init52_31 : initialOK (boxAt 52 31) (cachedGrid 52 31) base52_31 = true ∧
    basicTree 52 31 base52_31 = true := by
  have h : (initialOK (boxAt 52 31) (cachedGrid 52 31) base52_31 &&
      basicTree 52 31 base52_31) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_31 : Prepared 52 31 := Or.inr ⟨base52_31,init52_31⟩

end Stage8Universal.D512
