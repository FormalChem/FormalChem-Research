import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base65_16 : Nat := baseWord 65 16
theorem init65_16 : initialOK (boxAt 65 16) (cachedGrid 65 16) base65_16 = true ∧
    basicTree 65 16 base65_16 = true := by
  have h : (initialOK (boxAt 65 16) (cachedGrid 65 16) base65_16 &&
      basicTree 65 16 base65_16) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_16 : Prepared 65 16 := Or.inr ⟨base65_16,init65_16⟩
def base65_17 : Nat := baseWord 65 17
theorem init65_17 : initialOK (boxAt 65 17) (cachedGrid 65 17) base65_17 = true ∧
    basicTree 65 17 base65_17 = true := by
  have h : (initialOK (boxAt 65 17) (cachedGrid 65 17) base65_17 &&
      basicTree 65 17 base65_17) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_17 : Prepared 65 17 := Or.inr ⟨base65_17,init65_17⟩
def base65_18 : Nat := baseWord 65 18
theorem init65_18 : initialOK (boxAt 65 18) (cachedGrid 65 18) base65_18 = true ∧
    basicTree 65 18 base65_18 = true := by
  have h : (initialOK (boxAt 65 18) (cachedGrid 65 18) base65_18 &&
      basicTree 65 18 base65_18) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_18 : Prepared 65 18 := Or.inr ⟨base65_18,init65_18⟩
def base65_19 : Nat := baseWord 65 19
theorem init65_19 : initialOK (boxAt 65 19) (cachedGrid 65 19) base65_19 = true ∧
    basicTree 65 19 base65_19 = true := by
  have h : (initialOK (boxAt 65 19) (cachedGrid 65 19) base65_19 &&
      basicTree 65 19 base65_19) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_19 : Prepared 65 19 := Or.inr ⟨base65_19,init65_19⟩
def base65_20 : Nat := baseWord 65 20
theorem init65_20 : initialOK (boxAt 65 20) (cachedGrid 65 20) base65_20 = true ∧
    basicTree 65 20 base65_20 = true := by
  have h : (initialOK (boxAt 65 20) (cachedGrid 65 20) base65_20 &&
      basicTree 65 20 base65_20) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_20 : Prepared 65 20 := Or.inr ⟨base65_20,init65_20⟩
def base65_21 : Nat := baseWord 65 21
theorem init65_21 : initialOK (boxAt 65 21) (cachedGrid 65 21) base65_21 = true ∧
    basicTree 65 21 base65_21 = true := by
  have h : (initialOK (boxAt 65 21) (cachedGrid 65 21) base65_21 &&
      basicTree 65 21 base65_21) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_21 : Prepared 65 21 := Or.inr ⟨base65_21,init65_21⟩
def base65_22 : Nat := baseWord 65 22
theorem init65_22 : initialOK (boxAt 65 22) (cachedGrid 65 22) base65_22 = true ∧
    basicTree 65 22 base65_22 = true := by
  have h : (initialOK (boxAt 65 22) (cachedGrid 65 22) base65_22 &&
      basicTree 65 22 base65_22) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_22 : Prepared 65 22 := Or.inr ⟨base65_22,init65_22⟩
def base65_23 : Nat := baseWord 65 23
theorem init65_23 : initialOK (boxAt 65 23) (cachedGrid 65 23) base65_23 = true ∧
    basicTree 65 23 base65_23 = true := by
  have h : (initialOK (boxAt 65 23) (cachedGrid 65 23) base65_23 &&
      basicTree 65 23 base65_23) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_23 : Prepared 65 23 := Or.inr ⟨base65_23,init65_23⟩
def base65_24 : Nat := baseWord 65 24
theorem init65_24 : initialOK (boxAt 65 24) (cachedGrid 65 24) base65_24 = true ∧
    basicTree 65 24 base65_24 = true := by
  have h : (initialOK (boxAt 65 24) (cachedGrid 65 24) base65_24 &&
      basicTree 65 24 base65_24) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_24 : Prepared 65 24 := Or.inr ⟨base65_24,init65_24⟩
def base65_25 : Nat := baseWord 65 25
theorem init65_25 : initialOK (boxAt 65 25) (cachedGrid 65 25) base65_25 = true ∧
    basicTree 65 25 base65_25 = true := by
  have h : (initialOK (boxAt 65 25) (cachedGrid 65 25) base65_25 &&
      basicTree 65 25 base65_25) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_25 : Prepared 65 25 := Or.inr ⟨base65_25,init65_25⟩
def base65_26 : Nat := baseWord 65 26
theorem init65_26 : initialOK (boxAt 65 26) (cachedGrid 65 26) base65_26 = true ∧
    basicTree 65 26 base65_26 = true := by
  have h : (initialOK (boxAt 65 26) (cachedGrid 65 26) base65_26 &&
      basicTree 65 26 base65_26) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_26 : Prepared 65 26 := Or.inr ⟨base65_26,init65_26⟩
def base65_27 : Nat := baseWord 65 27
theorem init65_27 : initialOK (boxAt 65 27) (cachedGrid 65 27) base65_27 = true ∧
    basicTree 65 27 base65_27 = true := by
  have h : (initialOK (boxAt 65 27) (cachedGrid 65 27) base65_27 &&
      basicTree 65 27 base65_27) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_27 : Prepared 65 27 := Or.inr ⟨base65_27,init65_27⟩
def base65_28 : Nat := baseWord 65 28
theorem init65_28 : initialOK (boxAt 65 28) (cachedGrid 65 28) base65_28 = true ∧
    basicTree 65 28 base65_28 = true := by
  have h : (initialOK (boxAt 65 28) (cachedGrid 65 28) base65_28 &&
      basicTree 65 28 base65_28) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_28 : Prepared 65 28 := Or.inr ⟨base65_28,init65_28⟩
def base65_29 : Nat := baseWord 65 29
theorem init65_29 : initialOK (boxAt 65 29) (cachedGrid 65 29) base65_29 = true ∧
    basicTree 65 29 base65_29 = true := by
  have h : (initialOK (boxAt 65 29) (cachedGrid 65 29) base65_29 &&
      basicTree 65 29 base65_29) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_29 : Prepared 65 29 := Or.inr ⟨base65_29,init65_29⟩
def base65_30 : Nat := baseWord 65 30
theorem init65_30 : initialOK (boxAt 65 30) (cachedGrid 65 30) base65_30 = true ∧
    basicTree 65 30 base65_30 = true := by
  have h : (initialOK (boxAt 65 30) (cachedGrid 65 30) base65_30 &&
      basicTree 65 30 base65_30) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_30 : Prepared 65 30 := Or.inr ⟨base65_30,init65_30⟩
def base65_31 : Nat := baseWord 65 31
theorem init65_31 : initialOK (boxAt 65 31) (cachedGrid 65 31) base65_31 = true ∧
    basicTree 65 31 base65_31 = true := by
  have h : (initialOK (boxAt 65 31) (cachedGrid 65 31) base65_31 &&
      basicTree 65 31 base65_31) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_31 : Prepared 65 31 := Or.inr ⟨base65_31,init65_31⟩

end Stage8Universal.D512
