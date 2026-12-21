import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base66_16 : Nat := baseWord 66 16
theorem init66_16 : initialOK (boxAt 66 16) (cachedGrid 66 16) base66_16 = true ∧
    basicTree 66 16 base66_16 = true := by
  have h : (initialOK (boxAt 66 16) (cachedGrid 66 16) base66_16 &&
      basicTree 66 16 base66_16) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_16 : Prepared 66 16 := Or.inr ⟨base66_16,init66_16⟩
def base66_17 : Nat := baseWord 66 17
theorem init66_17 : initialOK (boxAt 66 17) (cachedGrid 66 17) base66_17 = true ∧
    basicTree 66 17 base66_17 = true := by
  have h : (initialOK (boxAt 66 17) (cachedGrid 66 17) base66_17 &&
      basicTree 66 17 base66_17) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_17 : Prepared 66 17 := Or.inr ⟨base66_17,init66_17⟩
def base66_18 : Nat := baseWord 66 18
theorem init66_18 : initialOK (boxAt 66 18) (cachedGrid 66 18) base66_18 = true ∧
    basicTree 66 18 base66_18 = true := by
  have h : (initialOK (boxAt 66 18) (cachedGrid 66 18) base66_18 &&
      basicTree 66 18 base66_18) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_18 : Prepared 66 18 := Or.inr ⟨base66_18,init66_18⟩
def base66_19 : Nat := baseWord 66 19
theorem init66_19 : initialOK (boxAt 66 19) (cachedGrid 66 19) base66_19 = true ∧
    basicTree 66 19 base66_19 = true := by
  have h : (initialOK (boxAt 66 19) (cachedGrid 66 19) base66_19 &&
      basicTree 66 19 base66_19) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_19 : Prepared 66 19 := Or.inr ⟨base66_19,init66_19⟩
def base66_20 : Nat := baseWord 66 20
theorem init66_20 : initialOK (boxAt 66 20) (cachedGrid 66 20) base66_20 = true ∧
    basicTree 66 20 base66_20 = true := by
  have h : (initialOK (boxAt 66 20) (cachedGrid 66 20) base66_20 &&
      basicTree 66 20 base66_20) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_20 : Prepared 66 20 := Or.inr ⟨base66_20,init66_20⟩
def base66_21 : Nat := baseWord 66 21
theorem init66_21 : initialOK (boxAt 66 21) (cachedGrid 66 21) base66_21 = true ∧
    basicTree 66 21 base66_21 = true := by
  have h : (initialOK (boxAt 66 21) (cachedGrid 66 21) base66_21 &&
      basicTree 66 21 base66_21) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_21 : Prepared 66 21 := Or.inr ⟨base66_21,init66_21⟩
def base66_22 : Nat := baseWord 66 22
theorem init66_22 : initialOK (boxAt 66 22) (cachedGrid 66 22) base66_22 = true ∧
    basicTree 66 22 base66_22 = true := by
  have h : (initialOK (boxAt 66 22) (cachedGrid 66 22) base66_22 &&
      basicTree 66 22 base66_22) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_22 : Prepared 66 22 := Or.inr ⟨base66_22,init66_22⟩
def base66_23 : Nat := baseWord 66 23
theorem init66_23 : initialOK (boxAt 66 23) (cachedGrid 66 23) base66_23 = true ∧
    basicTree 66 23 base66_23 = true := by
  have h : (initialOK (boxAt 66 23) (cachedGrid 66 23) base66_23 &&
      basicTree 66 23 base66_23) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_23 : Prepared 66 23 := Or.inr ⟨base66_23,init66_23⟩
def base66_24 : Nat := baseWord 66 24
theorem init66_24 : initialOK (boxAt 66 24) (cachedGrid 66 24) base66_24 = true ∧
    basicTree 66 24 base66_24 = true := by
  have h : (initialOK (boxAt 66 24) (cachedGrid 66 24) base66_24 &&
      basicTree 66 24 base66_24) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_24 : Prepared 66 24 := Or.inr ⟨base66_24,init66_24⟩
def base66_25 : Nat := baseWord 66 25
theorem init66_25 : initialOK (boxAt 66 25) (cachedGrid 66 25) base66_25 = true ∧
    basicTree 66 25 base66_25 = true := by
  have h : (initialOK (boxAt 66 25) (cachedGrid 66 25) base66_25 &&
      basicTree 66 25 base66_25) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_25 : Prepared 66 25 := Or.inr ⟨base66_25,init66_25⟩
def base66_26 : Nat := baseWord 66 26
theorem init66_26 : initialOK (boxAt 66 26) (cachedGrid 66 26) base66_26 = true ∧
    basicTree 66 26 base66_26 = true := by
  have h : (initialOK (boxAt 66 26) (cachedGrid 66 26) base66_26 &&
      basicTree 66 26 base66_26) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_26 : Prepared 66 26 := Or.inr ⟨base66_26,init66_26⟩
def base66_27 : Nat := baseWord 66 27
theorem init66_27 : initialOK (boxAt 66 27) (cachedGrid 66 27) base66_27 = true ∧
    basicTree 66 27 base66_27 = true := by
  have h : (initialOK (boxAt 66 27) (cachedGrid 66 27) base66_27 &&
      basicTree 66 27 base66_27) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_27 : Prepared 66 27 := Or.inr ⟨base66_27,init66_27⟩
def base66_28 : Nat := baseWord 66 28
theorem init66_28 : initialOK (boxAt 66 28) (cachedGrid 66 28) base66_28 = true ∧
    basicTree 66 28 base66_28 = true := by
  have h : (initialOK (boxAt 66 28) (cachedGrid 66 28) base66_28 &&
      basicTree 66 28 base66_28) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_28 : Prepared 66 28 := Or.inr ⟨base66_28,init66_28⟩
def base66_29 : Nat := baseWord 66 29
theorem init66_29 : initialOK (boxAt 66 29) (cachedGrid 66 29) base66_29 = true ∧
    basicTree 66 29 base66_29 = true := by
  have h : (initialOK (boxAt 66 29) (cachedGrid 66 29) base66_29 &&
      basicTree 66 29 base66_29) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_29 : Prepared 66 29 := Or.inr ⟨base66_29,init66_29⟩
def base66_30 : Nat := baseWord 66 30
theorem init66_30 : initialOK (boxAt 66 30) (cachedGrid 66 30) base66_30 = true ∧
    basicTree 66 30 base66_30 = true := by
  have h : (initialOK (boxAt 66 30) (cachedGrid 66 30) base66_30 &&
      basicTree 66 30 base66_30) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_30 : Prepared 66 30 := Or.inr ⟨base66_30,init66_30⟩
def base66_31 : Nat := baseWord 66 31
theorem init66_31 : initialOK (boxAt 66 31) (cachedGrid 66 31) base66_31 = true ∧
    basicTree 66 31 base66_31 = true := by
  have h : (initialOK (boxAt 66 31) (cachedGrid 66 31) base66_31 &&
      basicTree 66 31 base66_31) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_31 : Prepared 66 31 := Or.inr ⟨base66_31,init66_31⟩

end Stage8Universal.D512
