import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base57_16 : Nat := baseWord 57 16
theorem init57_16 : initialOK (boxAt 57 16) (cachedGrid 57 16) base57_16 = true ∧
    basicTree 57 16 base57_16 = true := by
  have h : (initialOK (boxAt 57 16) (cachedGrid 57 16) base57_16 &&
      basicTree 57 16 base57_16) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_16 : Prepared 57 16 := Or.inr ⟨base57_16,init57_16⟩
def base57_17 : Nat := baseWord 57 17
theorem init57_17 : initialOK (boxAt 57 17) (cachedGrid 57 17) base57_17 = true ∧
    basicTree 57 17 base57_17 = true := by
  have h : (initialOK (boxAt 57 17) (cachedGrid 57 17) base57_17 &&
      basicTree 57 17 base57_17) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_17 : Prepared 57 17 := Or.inr ⟨base57_17,init57_17⟩
def base57_18 : Nat := baseWord 57 18
theorem init57_18 : initialOK (boxAt 57 18) (cachedGrid 57 18) base57_18 = true ∧
    basicTree 57 18 base57_18 = true := by
  have h : (initialOK (boxAt 57 18) (cachedGrid 57 18) base57_18 &&
      basicTree 57 18 base57_18) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_18 : Prepared 57 18 := Or.inr ⟨base57_18,init57_18⟩
def base57_19 : Nat := baseWord 57 19
theorem init57_19 : initialOK (boxAt 57 19) (cachedGrid 57 19) base57_19 = true ∧
    basicTree 57 19 base57_19 = true := by
  have h : (initialOK (boxAt 57 19) (cachedGrid 57 19) base57_19 &&
      basicTree 57 19 base57_19) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_19 : Prepared 57 19 := Or.inr ⟨base57_19,init57_19⟩
def base57_20 : Nat := baseWord 57 20
theorem init57_20 : initialOK (boxAt 57 20) (cachedGrid 57 20) base57_20 = true ∧
    basicTree 57 20 base57_20 = true := by
  have h : (initialOK (boxAt 57 20) (cachedGrid 57 20) base57_20 &&
      basicTree 57 20 base57_20) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_20 : Prepared 57 20 := Or.inr ⟨base57_20,init57_20⟩
def base57_21 : Nat := baseWord 57 21
theorem init57_21 : initialOK (boxAt 57 21) (cachedGrid 57 21) base57_21 = true ∧
    basicTree 57 21 base57_21 = true := by
  have h : (initialOK (boxAt 57 21) (cachedGrid 57 21) base57_21 &&
      basicTree 57 21 base57_21) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_21 : Prepared 57 21 := Or.inr ⟨base57_21,init57_21⟩
def base57_22 : Nat := baseWord 57 22
theorem init57_22 : initialOK (boxAt 57 22) (cachedGrid 57 22) base57_22 = true ∧
    basicTree 57 22 base57_22 = true := by
  have h : (initialOK (boxAt 57 22) (cachedGrid 57 22) base57_22 &&
      basicTree 57 22 base57_22) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_22 : Prepared 57 22 := Or.inr ⟨base57_22,init57_22⟩
def base57_23 : Nat := baseWord 57 23
theorem init57_23 : initialOK (boxAt 57 23) (cachedGrid 57 23) base57_23 = true ∧
    basicTree 57 23 base57_23 = true := by
  have h : (initialOK (boxAt 57 23) (cachedGrid 57 23) base57_23 &&
      basicTree 57 23 base57_23) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_23 : Prepared 57 23 := Or.inr ⟨base57_23,init57_23⟩
def base57_24 : Nat := baseWord 57 24
theorem init57_24 : initialOK (boxAt 57 24) (cachedGrid 57 24) base57_24 = true ∧
    basicTree 57 24 base57_24 = true := by
  have h : (initialOK (boxAt 57 24) (cachedGrid 57 24) base57_24 &&
      basicTree 57 24 base57_24) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_24 : Prepared 57 24 := Or.inr ⟨base57_24,init57_24⟩
def base57_25 : Nat := baseWord 57 25
theorem init57_25 : initialOK (boxAt 57 25) (cachedGrid 57 25) base57_25 = true ∧
    basicTree 57 25 base57_25 = true := by
  have h : (initialOK (boxAt 57 25) (cachedGrid 57 25) base57_25 &&
      basicTree 57 25 base57_25) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_25 : Prepared 57 25 := Or.inr ⟨base57_25,init57_25⟩
def base57_26 : Nat := baseWord 57 26
theorem init57_26 : initialOK (boxAt 57 26) (cachedGrid 57 26) base57_26 = true ∧
    basicTree 57 26 base57_26 = true := by
  have h : (initialOK (boxAt 57 26) (cachedGrid 57 26) base57_26 &&
      basicTree 57 26 base57_26) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_26 : Prepared 57 26 := Or.inr ⟨base57_26,init57_26⟩
def base57_27 : Nat := baseWord 57 27
theorem init57_27 : initialOK (boxAt 57 27) (cachedGrid 57 27) base57_27 = true ∧
    basicTree 57 27 base57_27 = true := by
  have h : (initialOK (boxAt 57 27) (cachedGrid 57 27) base57_27 &&
      basicTree 57 27 base57_27) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_27 : Prepared 57 27 := Or.inr ⟨base57_27,init57_27⟩
def base57_28 : Nat := baseWord 57 28
theorem init57_28 : initialOK (boxAt 57 28) (cachedGrid 57 28) base57_28 = true ∧
    basicTree 57 28 base57_28 = true := by
  have h : (initialOK (boxAt 57 28) (cachedGrid 57 28) base57_28 &&
      basicTree 57 28 base57_28) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_28 : Prepared 57 28 := Or.inr ⟨base57_28,init57_28⟩
def base57_29 : Nat := baseWord 57 29
theorem init57_29 : initialOK (boxAt 57 29) (cachedGrid 57 29) base57_29 = true ∧
    basicTree 57 29 base57_29 = true := by
  have h : (initialOK (boxAt 57 29) (cachedGrid 57 29) base57_29 &&
      basicTree 57 29 base57_29) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_29 : Prepared 57 29 := Or.inr ⟨base57_29,init57_29⟩
def base57_30 : Nat := baseWord 57 30
theorem init57_30 : initialOK (boxAt 57 30) (cachedGrid 57 30) base57_30 = true ∧
    basicTree 57 30 base57_30 = true := by
  have h : (initialOK (boxAt 57 30) (cachedGrid 57 30) base57_30 &&
      basicTree 57 30 base57_30) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_30 : Prepared 57 30 := Or.inr ⟨base57_30,init57_30⟩
def base57_31 : Nat := baseWord 57 31
theorem init57_31 : initialOK (boxAt 57 31) (cachedGrid 57 31) base57_31 = true ∧
    basicTree 57 31 base57_31 = true := by
  have h : (initialOK (boxAt 57 31) (cachedGrid 57 31) base57_31 &&
      basicTree 57 31 base57_31) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_31 : Prepared 57 31 := Or.inr ⟨base57_31,init57_31⟩

end Stage8Universal.D512
