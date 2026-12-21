import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base55_16 : Nat := baseWord 55 16
theorem init55_16 : initialOK (boxAt 55 16) (cachedGrid 55 16) base55_16 = true ∧
    basicTree 55 16 base55_16 = true := by
  have h : (initialOK (boxAt 55 16) (cachedGrid 55 16) base55_16 &&
      basicTree 55 16 base55_16) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_16 : Prepared 55 16 := Or.inr ⟨base55_16,init55_16⟩
def base55_17 : Nat := baseWord 55 17
theorem init55_17 : initialOK (boxAt 55 17) (cachedGrid 55 17) base55_17 = true ∧
    basicTree 55 17 base55_17 = true := by
  have h : (initialOK (boxAt 55 17) (cachedGrid 55 17) base55_17 &&
      basicTree 55 17 base55_17) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_17 : Prepared 55 17 := Or.inr ⟨base55_17,init55_17⟩
def base55_18 : Nat := baseWord 55 18
theorem init55_18 : initialOK (boxAt 55 18) (cachedGrid 55 18) base55_18 = true ∧
    basicTree 55 18 base55_18 = true := by
  have h : (initialOK (boxAt 55 18) (cachedGrid 55 18) base55_18 &&
      basicTree 55 18 base55_18) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_18 : Prepared 55 18 := Or.inr ⟨base55_18,init55_18⟩
def base55_19 : Nat := baseWord 55 19
theorem init55_19 : initialOK (boxAt 55 19) (cachedGrid 55 19) base55_19 = true ∧
    basicTree 55 19 base55_19 = true := by
  have h : (initialOK (boxAt 55 19) (cachedGrid 55 19) base55_19 &&
      basicTree 55 19 base55_19) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_19 : Prepared 55 19 := Or.inr ⟨base55_19,init55_19⟩
def base55_20 : Nat := baseWord 55 20
theorem init55_20 : initialOK (boxAt 55 20) (cachedGrid 55 20) base55_20 = true ∧
    basicTree 55 20 base55_20 = true := by
  have h : (initialOK (boxAt 55 20) (cachedGrid 55 20) base55_20 &&
      basicTree 55 20 base55_20) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_20 : Prepared 55 20 := Or.inr ⟨base55_20,init55_20⟩
def base55_21 : Nat := baseWord 55 21
theorem init55_21 : initialOK (boxAt 55 21) (cachedGrid 55 21) base55_21 = true ∧
    basicTree 55 21 base55_21 = true := by
  have h : (initialOK (boxAt 55 21) (cachedGrid 55 21) base55_21 &&
      basicTree 55 21 base55_21) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_21 : Prepared 55 21 := Or.inr ⟨base55_21,init55_21⟩
def base55_22 : Nat := baseWord 55 22
theorem init55_22 : initialOK (boxAt 55 22) (cachedGrid 55 22) base55_22 = true ∧
    basicTree 55 22 base55_22 = true := by
  have h : (initialOK (boxAt 55 22) (cachedGrid 55 22) base55_22 &&
      basicTree 55 22 base55_22) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_22 : Prepared 55 22 := Or.inr ⟨base55_22,init55_22⟩
def base55_23 : Nat := baseWord 55 23
theorem init55_23 : initialOK (boxAt 55 23) (cachedGrid 55 23) base55_23 = true ∧
    basicTree 55 23 base55_23 = true := by
  have h : (initialOK (boxAt 55 23) (cachedGrid 55 23) base55_23 &&
      basicTree 55 23 base55_23) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_23 : Prepared 55 23 := Or.inr ⟨base55_23,init55_23⟩
def base55_24 : Nat := baseWord 55 24
theorem init55_24 : initialOK (boxAt 55 24) (cachedGrid 55 24) base55_24 = true ∧
    basicTree 55 24 base55_24 = true := by
  have h : (initialOK (boxAt 55 24) (cachedGrid 55 24) base55_24 &&
      basicTree 55 24 base55_24) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_24 : Prepared 55 24 := Or.inr ⟨base55_24,init55_24⟩
def base55_25 : Nat := baseWord 55 25
theorem init55_25 : initialOK (boxAt 55 25) (cachedGrid 55 25) base55_25 = true ∧
    basicTree 55 25 base55_25 = true := by
  have h : (initialOK (boxAt 55 25) (cachedGrid 55 25) base55_25 &&
      basicTree 55 25 base55_25) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_25 : Prepared 55 25 := Or.inr ⟨base55_25,init55_25⟩
def base55_26 : Nat := baseWord 55 26
theorem init55_26 : initialOK (boxAt 55 26) (cachedGrid 55 26) base55_26 = true ∧
    basicTree 55 26 base55_26 = true := by
  have h : (initialOK (boxAt 55 26) (cachedGrid 55 26) base55_26 &&
      basicTree 55 26 base55_26) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_26 : Prepared 55 26 := Or.inr ⟨base55_26,init55_26⟩
def base55_27 : Nat := baseWord 55 27
theorem init55_27 : initialOK (boxAt 55 27) (cachedGrid 55 27) base55_27 = true ∧
    basicTree 55 27 base55_27 = true := by
  have h : (initialOK (boxAt 55 27) (cachedGrid 55 27) base55_27 &&
      basicTree 55 27 base55_27) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_27 : Prepared 55 27 := Or.inr ⟨base55_27,init55_27⟩
def base55_28 : Nat := baseWord 55 28
theorem init55_28 : initialOK (boxAt 55 28) (cachedGrid 55 28) base55_28 = true ∧
    basicTree 55 28 base55_28 = true := by
  have h : (initialOK (boxAt 55 28) (cachedGrid 55 28) base55_28 &&
      basicTree 55 28 base55_28) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_28 : Prepared 55 28 := Or.inr ⟨base55_28,init55_28⟩
def base55_29 : Nat := baseWord 55 29
theorem init55_29 : initialOK (boxAt 55 29) (cachedGrid 55 29) base55_29 = true ∧
    basicTree 55 29 base55_29 = true := by
  have h : (initialOK (boxAt 55 29) (cachedGrid 55 29) base55_29 &&
      basicTree 55 29 base55_29) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_29 : Prepared 55 29 := Or.inr ⟨base55_29,init55_29⟩
def base55_30 : Nat := baseWord 55 30
theorem init55_30 : initialOK (boxAt 55 30) (cachedGrid 55 30) base55_30 = true ∧
    basicTree 55 30 base55_30 = true := by
  have h : (initialOK (boxAt 55 30) (cachedGrid 55 30) base55_30 &&
      basicTree 55 30 base55_30) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_30 : Prepared 55 30 := Or.inr ⟨base55_30,init55_30⟩
def base55_31 : Nat := baseWord 55 31
theorem init55_31 : initialOK (boxAt 55 31) (cachedGrid 55 31) base55_31 = true ∧
    basicTree 55 31 base55_31 = true := by
  have h : (initialOK (boxAt 55 31) (cachedGrid 55 31) base55_31 &&
      basicTree 55 31 base55_31) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_31 : Prepared 55 31 := Or.inr ⟨base55_31,init55_31⟩

end Stage8Universal.D512
