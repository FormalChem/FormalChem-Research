import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base23_16 : Nat := baseWord 23 16
theorem init23_16 : initialOK (boxAt 23 16) (cachedGrid 23 16) base23_16 = true ∧
    basicTree 23 16 base23_16 = true := by
  have h : (initialOK (boxAt 23 16) (cachedGrid 23 16) base23_16 &&
      basicTree 23 16 base23_16) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_16 : Prepared 23 16 := Or.inr ⟨base23_16,init23_16⟩
def base23_17 : Nat := baseWord 23 17
theorem init23_17 : initialOK (boxAt 23 17) (cachedGrid 23 17) base23_17 = true ∧
    basicTree 23 17 base23_17 = true := by
  have h : (initialOK (boxAt 23 17) (cachedGrid 23 17) base23_17 &&
      basicTree 23 17 base23_17) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_17 : Prepared 23 17 := Or.inr ⟨base23_17,init23_17⟩
def base23_18 : Nat := baseWord 23 18
theorem init23_18 : initialOK (boxAt 23 18) (cachedGrid 23 18) base23_18 = true ∧
    basicTree 23 18 base23_18 = true := by
  have h : (initialOK (boxAt 23 18) (cachedGrid 23 18) base23_18 &&
      basicTree 23 18 base23_18) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_18 : Prepared 23 18 := Or.inr ⟨base23_18,init23_18⟩
def base23_19 : Nat := baseWord 23 19
theorem init23_19 : initialOK (boxAt 23 19) (cachedGrid 23 19) base23_19 = true ∧
    basicTree 23 19 base23_19 = true := by
  have h : (initialOK (boxAt 23 19) (cachedGrid 23 19) base23_19 &&
      basicTree 23 19 base23_19) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_19 : Prepared 23 19 := Or.inr ⟨base23_19,init23_19⟩
def base23_20 : Nat := baseWord 23 20
theorem init23_20 : initialOK (boxAt 23 20) (cachedGrid 23 20) base23_20 = true ∧
    basicTree 23 20 base23_20 = true := by
  have h : (initialOK (boxAt 23 20) (cachedGrid 23 20) base23_20 &&
      basicTree 23 20 base23_20) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_20 : Prepared 23 20 := Or.inr ⟨base23_20,init23_20⟩
def base23_21 : Nat := baseWord 23 21
theorem init23_21 : initialOK (boxAt 23 21) (cachedGrid 23 21) base23_21 = true ∧
    basicTree 23 21 base23_21 = true := by
  have h : (initialOK (boxAt 23 21) (cachedGrid 23 21) base23_21 &&
      basicTree 23 21 base23_21) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_21 : Prepared 23 21 := Or.inr ⟨base23_21,init23_21⟩
def base23_22 : Nat := baseWord 23 22
theorem init23_22 : initialOK (boxAt 23 22) (cachedGrid 23 22) base23_22 = true ∧
    basicTree 23 22 base23_22 = true := by
  have h : (initialOK (boxAt 23 22) (cachedGrid 23 22) base23_22 &&
      basicTree 23 22 base23_22) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_22 : Prepared 23 22 := Or.inr ⟨base23_22,init23_22⟩
def base23_23 : Nat := baseWord 23 23
theorem init23_23 : initialOK (boxAt 23 23) (cachedGrid 23 23) base23_23 = true ∧
    basicTree 23 23 base23_23 = true := by
  have h : (initialOK (boxAt 23 23) (cachedGrid 23 23) base23_23 &&
      basicTree 23 23 base23_23) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_23 : Prepared 23 23 := Or.inr ⟨base23_23,init23_23⟩
def base23_24 : Nat := baseWord 23 24
theorem init23_24 : initialOK (boxAt 23 24) (cachedGrid 23 24) base23_24 = true ∧
    basicTree 23 24 base23_24 = true := by
  have h : (initialOK (boxAt 23 24) (cachedGrid 23 24) base23_24 &&
      basicTree 23 24 base23_24) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_24 : Prepared 23 24 := Or.inr ⟨base23_24,init23_24⟩
def base23_25 : Nat := baseWord 23 25
theorem init23_25 : initialOK (boxAt 23 25) (cachedGrid 23 25) base23_25 = true ∧
    basicTree 23 25 base23_25 = true := by
  have h : (initialOK (boxAt 23 25) (cachedGrid 23 25) base23_25 &&
      basicTree 23 25 base23_25) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_25 : Prepared 23 25 := Or.inr ⟨base23_25,init23_25⟩
def base23_26 : Nat := baseWord 23 26
theorem init23_26 : initialOK (boxAt 23 26) (cachedGrid 23 26) base23_26 = true ∧
    basicTree 23 26 base23_26 = true := by
  have h : (initialOK (boxAt 23 26) (cachedGrid 23 26) base23_26 &&
      basicTree 23 26 base23_26) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_26 : Prepared 23 26 := Or.inr ⟨base23_26,init23_26⟩
def base23_27 : Nat := baseWord 23 27
theorem init23_27 : initialOK (boxAt 23 27) (cachedGrid 23 27) base23_27 = true ∧
    basicTree 23 27 base23_27 = true := by
  have h : (initialOK (boxAt 23 27) (cachedGrid 23 27) base23_27 &&
      basicTree 23 27 base23_27) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_27 : Prepared 23 27 := Or.inr ⟨base23_27,init23_27⟩
def base23_28 : Nat := baseWord 23 28
theorem init23_28 : initialOK (boxAt 23 28) (cachedGrid 23 28) base23_28 = true ∧
    basicTree 23 28 base23_28 = true := by
  have h : (initialOK (boxAt 23 28) (cachedGrid 23 28) base23_28 &&
      basicTree 23 28 base23_28) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_28 : Prepared 23 28 := Or.inr ⟨base23_28,init23_28⟩
def base23_29 : Nat := baseWord 23 29
theorem init23_29 : initialOK (boxAt 23 29) (cachedGrid 23 29) base23_29 = true ∧
    basicTree 23 29 base23_29 = true := by
  have h : (initialOK (boxAt 23 29) (cachedGrid 23 29) base23_29 &&
      basicTree 23 29 base23_29) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_29 : Prepared 23 29 := Or.inr ⟨base23_29,init23_29⟩
def base23_30 : Nat := baseWord 23 30
theorem init23_30 : initialOK (boxAt 23 30) (cachedGrid 23 30) base23_30 = true ∧
    basicTree 23 30 base23_30 = true := by
  have h : (initialOK (boxAt 23 30) (cachedGrid 23 30) base23_30 &&
      basicTree 23 30 base23_30) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_30 : Prepared 23 30 := Or.inr ⟨base23_30,init23_30⟩
def base23_31 : Nat := baseWord 23 31
theorem init23_31 : initialOK (boxAt 23 31) (cachedGrid 23 31) base23_31 = true ∧
    basicTree 23 31 base23_31 = true := by
  have h : (initialOK (boxAt 23 31) (cachedGrid 23 31) base23_31 &&
      basicTree 23 31 base23_31) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_31 : Prepared 23 31 := Or.inr ⟨base23_31,init23_31⟩

end Stage8Universal.D512
