import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base38_16 : Nat := baseWord 38 16
theorem init38_16 : initialOK (boxAt 38 16) (cachedGrid 38 16) base38_16 = true ∧
    basicTree 38 16 base38_16 = true := by
  have h : (initialOK (boxAt 38 16) (cachedGrid 38 16) base38_16 &&
      basicTree 38 16 base38_16) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_16 : Prepared 38 16 := Or.inr ⟨base38_16,init38_16⟩
def base38_17 : Nat := baseWord 38 17
theorem init38_17 : initialOK (boxAt 38 17) (cachedGrid 38 17) base38_17 = true ∧
    basicTree 38 17 base38_17 = true := by
  have h : (initialOK (boxAt 38 17) (cachedGrid 38 17) base38_17 &&
      basicTree 38 17 base38_17) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_17 : Prepared 38 17 := Or.inr ⟨base38_17,init38_17⟩
def base38_18 : Nat := baseWord 38 18
theorem init38_18 : initialOK (boxAt 38 18) (cachedGrid 38 18) base38_18 = true ∧
    basicTree 38 18 base38_18 = true := by
  have h : (initialOK (boxAt 38 18) (cachedGrid 38 18) base38_18 &&
      basicTree 38 18 base38_18) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_18 : Prepared 38 18 := Or.inr ⟨base38_18,init38_18⟩
def base38_19 : Nat := baseWord 38 19
theorem init38_19 : initialOK (boxAt 38 19) (cachedGrid 38 19) base38_19 = true ∧
    basicTree 38 19 base38_19 = true := by
  have h : (initialOK (boxAt 38 19) (cachedGrid 38 19) base38_19 &&
      basicTree 38 19 base38_19) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_19 : Prepared 38 19 := Or.inr ⟨base38_19,init38_19⟩
def base38_20 : Nat := baseWord 38 20
theorem init38_20 : initialOK (boxAt 38 20) (cachedGrid 38 20) base38_20 = true ∧
    basicTree 38 20 base38_20 = true := by
  have h : (initialOK (boxAt 38 20) (cachedGrid 38 20) base38_20 &&
      basicTree 38 20 base38_20) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_20 : Prepared 38 20 := Or.inr ⟨base38_20,init38_20⟩
def base38_21 : Nat := baseWord 38 21
theorem init38_21 : initialOK (boxAt 38 21) (cachedGrid 38 21) base38_21 = true ∧
    basicTree 38 21 base38_21 = true := by
  have h : (initialOK (boxAt 38 21) (cachedGrid 38 21) base38_21 &&
      basicTree 38 21 base38_21) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_21 : Prepared 38 21 := Or.inr ⟨base38_21,init38_21⟩
def base38_22 : Nat := baseWord 38 22
theorem init38_22 : initialOK (boxAt 38 22) (cachedGrid 38 22) base38_22 = true ∧
    basicTree 38 22 base38_22 = true := by
  have h : (initialOK (boxAt 38 22) (cachedGrid 38 22) base38_22 &&
      basicTree 38 22 base38_22) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_22 : Prepared 38 22 := Or.inr ⟨base38_22,init38_22⟩
def base38_23 : Nat := baseWord 38 23
theorem init38_23 : initialOK (boxAt 38 23) (cachedGrid 38 23) base38_23 = true ∧
    basicTree 38 23 base38_23 = true := by
  have h : (initialOK (boxAt 38 23) (cachedGrid 38 23) base38_23 &&
      basicTree 38 23 base38_23) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_23 : Prepared 38 23 := Or.inr ⟨base38_23,init38_23⟩
def base38_24 : Nat := baseWord 38 24
theorem init38_24 : initialOK (boxAt 38 24) (cachedGrid 38 24) base38_24 = true ∧
    basicTree 38 24 base38_24 = true := by
  have h : (initialOK (boxAt 38 24) (cachedGrid 38 24) base38_24 &&
      basicTree 38 24 base38_24) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_24 : Prepared 38 24 := Or.inr ⟨base38_24,init38_24⟩
def base38_25 : Nat := baseWord 38 25
theorem init38_25 : initialOK (boxAt 38 25) (cachedGrid 38 25) base38_25 = true ∧
    basicTree 38 25 base38_25 = true := by
  have h : (initialOK (boxAt 38 25) (cachedGrid 38 25) base38_25 &&
      basicTree 38 25 base38_25) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_25 : Prepared 38 25 := Or.inr ⟨base38_25,init38_25⟩
def base38_26 : Nat := baseWord 38 26
theorem init38_26 : initialOK (boxAt 38 26) (cachedGrid 38 26) base38_26 = true ∧
    basicTree 38 26 base38_26 = true := by
  have h : (initialOK (boxAt 38 26) (cachedGrid 38 26) base38_26 &&
      basicTree 38 26 base38_26) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_26 : Prepared 38 26 := Or.inr ⟨base38_26,init38_26⟩
def base38_27 : Nat := baseWord 38 27
theorem init38_27 : initialOK (boxAt 38 27) (cachedGrid 38 27) base38_27 = true ∧
    basicTree 38 27 base38_27 = true := by
  have h : (initialOK (boxAt 38 27) (cachedGrid 38 27) base38_27 &&
      basicTree 38 27 base38_27) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_27 : Prepared 38 27 := Or.inr ⟨base38_27,init38_27⟩
def base38_28 : Nat := baseWord 38 28
theorem init38_28 : initialOK (boxAt 38 28) (cachedGrid 38 28) base38_28 = true ∧
    basicTree 38 28 base38_28 = true := by
  have h : (initialOK (boxAt 38 28) (cachedGrid 38 28) base38_28 &&
      basicTree 38 28 base38_28) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_28 : Prepared 38 28 := Or.inr ⟨base38_28,init38_28⟩
def base38_29 : Nat := baseWord 38 29
theorem init38_29 : initialOK (boxAt 38 29) (cachedGrid 38 29) base38_29 = true ∧
    basicTree 38 29 base38_29 = true := by
  have h : (initialOK (boxAt 38 29) (cachedGrid 38 29) base38_29 &&
      basicTree 38 29 base38_29) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_29 : Prepared 38 29 := Or.inr ⟨base38_29,init38_29⟩
def base38_30 : Nat := baseWord 38 30
theorem init38_30 : initialOK (boxAt 38 30) (cachedGrid 38 30) base38_30 = true ∧
    basicTree 38 30 base38_30 = true := by
  have h : (initialOK (boxAt 38 30) (cachedGrid 38 30) base38_30 &&
      basicTree 38 30 base38_30) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_30 : Prepared 38 30 := Or.inr ⟨base38_30,init38_30⟩
def base38_31 : Nat := baseWord 38 31
theorem init38_31 : initialOK (boxAt 38 31) (cachedGrid 38 31) base38_31 = true ∧
    basicTree 38 31 base38_31 = true := by
  have h : (initialOK (boxAt 38 31) (cachedGrid 38 31) base38_31 &&
      basicTree 38 31 base38_31) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_31 : Prepared 38 31 := Or.inr ⟨base38_31,init38_31⟩

end Stage8Universal.D512
