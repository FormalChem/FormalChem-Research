import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base45_16 : Nat := baseWord 45 16
theorem init45_16 : initialOK (boxAt 45 16) (cachedGrid 45 16) base45_16 = true ∧
    basicTree 45 16 base45_16 = true := by
  have h : (initialOK (boxAt 45 16) (cachedGrid 45 16) base45_16 &&
      basicTree 45 16 base45_16) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_16 : Prepared 45 16 := Or.inr ⟨base45_16,init45_16⟩
def base45_17 : Nat := baseWord 45 17
theorem init45_17 : initialOK (boxAt 45 17) (cachedGrid 45 17) base45_17 = true ∧
    basicTree 45 17 base45_17 = true := by
  have h : (initialOK (boxAt 45 17) (cachedGrid 45 17) base45_17 &&
      basicTree 45 17 base45_17) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_17 : Prepared 45 17 := Or.inr ⟨base45_17,init45_17⟩
def base45_18 : Nat := baseWord 45 18
theorem init45_18 : initialOK (boxAt 45 18) (cachedGrid 45 18) base45_18 = true ∧
    basicTree 45 18 base45_18 = true := by
  have h : (initialOK (boxAt 45 18) (cachedGrid 45 18) base45_18 &&
      basicTree 45 18 base45_18) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_18 : Prepared 45 18 := Or.inr ⟨base45_18,init45_18⟩
def base45_19 : Nat := baseWord 45 19
theorem init45_19 : initialOK (boxAt 45 19) (cachedGrid 45 19) base45_19 = true ∧
    basicTree 45 19 base45_19 = true := by
  have h : (initialOK (boxAt 45 19) (cachedGrid 45 19) base45_19 &&
      basicTree 45 19 base45_19) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_19 : Prepared 45 19 := Or.inr ⟨base45_19,init45_19⟩
def base45_20 : Nat := baseWord 45 20
theorem init45_20 : initialOK (boxAt 45 20) (cachedGrid 45 20) base45_20 = true ∧
    basicTree 45 20 base45_20 = true := by
  have h : (initialOK (boxAt 45 20) (cachedGrid 45 20) base45_20 &&
      basicTree 45 20 base45_20) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_20 : Prepared 45 20 := Or.inr ⟨base45_20,init45_20⟩
def base45_21 : Nat := baseWord 45 21
theorem init45_21 : initialOK (boxAt 45 21) (cachedGrid 45 21) base45_21 = true ∧
    basicTree 45 21 base45_21 = true := by
  have h : (initialOK (boxAt 45 21) (cachedGrid 45 21) base45_21 &&
      basicTree 45 21 base45_21) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_21 : Prepared 45 21 := Or.inr ⟨base45_21,init45_21⟩
def base45_22 : Nat := baseWord 45 22
theorem init45_22 : initialOK (boxAt 45 22) (cachedGrid 45 22) base45_22 = true ∧
    basicTree 45 22 base45_22 = true := by
  have h : (initialOK (boxAt 45 22) (cachedGrid 45 22) base45_22 &&
      basicTree 45 22 base45_22) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_22 : Prepared 45 22 := Or.inr ⟨base45_22,init45_22⟩
def base45_23 : Nat := baseWord 45 23
theorem init45_23 : initialOK (boxAt 45 23) (cachedGrid 45 23) base45_23 = true ∧
    basicTree 45 23 base45_23 = true := by
  have h : (initialOK (boxAt 45 23) (cachedGrid 45 23) base45_23 &&
      basicTree 45 23 base45_23) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_23 : Prepared 45 23 := Or.inr ⟨base45_23,init45_23⟩
def base45_24 : Nat := baseWord 45 24
theorem init45_24 : initialOK (boxAt 45 24) (cachedGrid 45 24) base45_24 = true ∧
    basicTree 45 24 base45_24 = true := by
  have h : (initialOK (boxAt 45 24) (cachedGrid 45 24) base45_24 &&
      basicTree 45 24 base45_24) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_24 : Prepared 45 24 := Or.inr ⟨base45_24,init45_24⟩
def base45_25 : Nat := baseWord 45 25
theorem init45_25 : initialOK (boxAt 45 25) (cachedGrid 45 25) base45_25 = true ∧
    basicTree 45 25 base45_25 = true := by
  have h : (initialOK (boxAt 45 25) (cachedGrid 45 25) base45_25 &&
      basicTree 45 25 base45_25) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_25 : Prepared 45 25 := Or.inr ⟨base45_25,init45_25⟩
def base45_26 : Nat := baseWord 45 26
theorem init45_26 : initialOK (boxAt 45 26) (cachedGrid 45 26) base45_26 = true ∧
    basicTree 45 26 base45_26 = true := by
  have h : (initialOK (boxAt 45 26) (cachedGrid 45 26) base45_26 &&
      basicTree 45 26 base45_26) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_26 : Prepared 45 26 := Or.inr ⟨base45_26,init45_26⟩
def base45_27 : Nat := baseWord 45 27
theorem init45_27 : initialOK (boxAt 45 27) (cachedGrid 45 27) base45_27 = true ∧
    basicTree 45 27 base45_27 = true := by
  have h : (initialOK (boxAt 45 27) (cachedGrid 45 27) base45_27 &&
      basicTree 45 27 base45_27) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_27 : Prepared 45 27 := Or.inr ⟨base45_27,init45_27⟩
def base45_28 : Nat := baseWord 45 28
theorem init45_28 : initialOK (boxAt 45 28) (cachedGrid 45 28) base45_28 = true ∧
    basicTree 45 28 base45_28 = true := by
  have h : (initialOK (boxAt 45 28) (cachedGrid 45 28) base45_28 &&
      basicTree 45 28 base45_28) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_28 : Prepared 45 28 := Or.inr ⟨base45_28,init45_28⟩
def base45_29 : Nat := baseWord 45 29
theorem init45_29 : initialOK (boxAt 45 29) (cachedGrid 45 29) base45_29 = true ∧
    basicTree 45 29 base45_29 = true := by
  have h : (initialOK (boxAt 45 29) (cachedGrid 45 29) base45_29 &&
      basicTree 45 29 base45_29) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_29 : Prepared 45 29 := Or.inr ⟨base45_29,init45_29⟩
def base45_30 : Nat := baseWord 45 30
theorem init45_30 : initialOK (boxAt 45 30) (cachedGrid 45 30) base45_30 = true ∧
    basicTree 45 30 base45_30 = true := by
  have h : (initialOK (boxAt 45 30) (cachedGrid 45 30) base45_30 &&
      basicTree 45 30 base45_30) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_30 : Prepared 45 30 := Or.inr ⟨base45_30,init45_30⟩
def base45_31 : Nat := baseWord 45 31
theorem init45_31 : initialOK (boxAt 45 31) (cachedGrid 45 31) base45_31 = true ∧
    basicTree 45 31 base45_31 = true := by
  have h : (initialOK (boxAt 45 31) (cachedGrid 45 31) base45_31 &&
      basicTree 45 31 base45_31) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_31 : Prepared 45 31 := Or.inr ⟨base45_31,init45_31⟩

end Stage8Universal.D512
