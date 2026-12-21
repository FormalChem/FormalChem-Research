import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base13_16 : Nat := baseWord 13 16
theorem init13_16 : initialOK (boxAt 13 16) (cachedGrid 13 16) base13_16 = true ∧
    basicTree 13 16 base13_16 = true := by
  have h : (initialOK (boxAt 13 16) (cachedGrid 13 16) base13_16 &&
      basicTree 13 16 base13_16) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_16 : Prepared 13 16 := Or.inr ⟨base13_16,init13_16⟩
def base13_17 : Nat := baseWord 13 17
theorem init13_17 : initialOK (boxAt 13 17) (cachedGrid 13 17) base13_17 = true ∧
    basicTree 13 17 base13_17 = true := by
  have h : (initialOK (boxAt 13 17) (cachedGrid 13 17) base13_17 &&
      basicTree 13 17 base13_17) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_17 : Prepared 13 17 := Or.inr ⟨base13_17,init13_17⟩
def base13_18 : Nat := baseWord 13 18
theorem init13_18 : initialOK (boxAt 13 18) (cachedGrid 13 18) base13_18 = true ∧
    basicTree 13 18 base13_18 = true := by
  have h : (initialOK (boxAt 13 18) (cachedGrid 13 18) base13_18 &&
      basicTree 13 18 base13_18) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_18 : Prepared 13 18 := Or.inr ⟨base13_18,init13_18⟩
def base13_19 : Nat := baseWord 13 19
theorem init13_19 : initialOK (boxAt 13 19) (cachedGrid 13 19) base13_19 = true ∧
    basicTree 13 19 base13_19 = true := by
  have h : (initialOK (boxAt 13 19) (cachedGrid 13 19) base13_19 &&
      basicTree 13 19 base13_19) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_19 : Prepared 13 19 := Or.inr ⟨base13_19,init13_19⟩
def base13_20 : Nat := baseWord 13 20
theorem init13_20 : initialOK (boxAt 13 20) (cachedGrid 13 20) base13_20 = true ∧
    basicTree 13 20 base13_20 = true := by
  have h : (initialOK (boxAt 13 20) (cachedGrid 13 20) base13_20 &&
      basicTree 13 20 base13_20) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_20 : Prepared 13 20 := Or.inr ⟨base13_20,init13_20⟩
def base13_21 : Nat := baseWord 13 21
theorem init13_21 : initialOK (boxAt 13 21) (cachedGrid 13 21) base13_21 = true ∧
    basicTree 13 21 base13_21 = true := by
  have h : (initialOK (boxAt 13 21) (cachedGrid 13 21) base13_21 &&
      basicTree 13 21 base13_21) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_21 : Prepared 13 21 := Or.inr ⟨base13_21,init13_21⟩
def base13_22 : Nat := baseWord 13 22
theorem init13_22 : initialOK (boxAt 13 22) (cachedGrid 13 22) base13_22 = true ∧
    basicTree 13 22 base13_22 = true := by
  have h : (initialOK (boxAt 13 22) (cachedGrid 13 22) base13_22 &&
      basicTree 13 22 base13_22) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_22 : Prepared 13 22 := Or.inr ⟨base13_22,init13_22⟩
def base13_23 : Nat := baseWord 13 23
theorem init13_23 : initialOK (boxAt 13 23) (cachedGrid 13 23) base13_23 = true ∧
    basicTree 13 23 base13_23 = true := by
  have h : (initialOK (boxAt 13 23) (cachedGrid 13 23) base13_23 &&
      basicTree 13 23 base13_23) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_23 : Prepared 13 23 := Or.inr ⟨base13_23,init13_23⟩
def base13_24 : Nat := baseWord 13 24
theorem init13_24 : initialOK (boxAt 13 24) (cachedGrid 13 24) base13_24 = true ∧
    basicTree 13 24 base13_24 = true := by
  have h : (initialOK (boxAt 13 24) (cachedGrid 13 24) base13_24 &&
      basicTree 13 24 base13_24) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_24 : Prepared 13 24 := Or.inr ⟨base13_24,init13_24⟩
def base13_25 : Nat := baseWord 13 25
theorem init13_25 : initialOK (boxAt 13 25) (cachedGrid 13 25) base13_25 = true ∧
    basicTree 13 25 base13_25 = true := by
  have h : (initialOK (boxAt 13 25) (cachedGrid 13 25) base13_25 &&
      basicTree 13 25 base13_25) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_25 : Prepared 13 25 := Or.inr ⟨base13_25,init13_25⟩
def base13_26 : Nat := baseWord 13 26
theorem init13_26 : initialOK (boxAt 13 26) (cachedGrid 13 26) base13_26 = true ∧
    basicTree 13 26 base13_26 = true := by
  have h : (initialOK (boxAt 13 26) (cachedGrid 13 26) base13_26 &&
      basicTree 13 26 base13_26) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_26 : Prepared 13 26 := Or.inr ⟨base13_26,init13_26⟩
def base13_27 : Nat := baseWord 13 27
theorem init13_27 : initialOK (boxAt 13 27) (cachedGrid 13 27) base13_27 = true ∧
    basicTree 13 27 base13_27 = true := by
  have h : (initialOK (boxAt 13 27) (cachedGrid 13 27) base13_27 &&
      basicTree 13 27 base13_27) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_27 : Prepared 13 27 := Or.inr ⟨base13_27,init13_27⟩
def base13_28 : Nat := baseWord 13 28
theorem init13_28 : initialOK (boxAt 13 28) (cachedGrid 13 28) base13_28 = true ∧
    basicTree 13 28 base13_28 = true := by
  have h : (initialOK (boxAt 13 28) (cachedGrid 13 28) base13_28 &&
      basicTree 13 28 base13_28) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_28 : Prepared 13 28 := Or.inr ⟨base13_28,init13_28⟩
def base13_29 : Nat := baseWord 13 29
theorem init13_29 : initialOK (boxAt 13 29) (cachedGrid 13 29) base13_29 = true ∧
    basicTree 13 29 base13_29 = true := by
  have h : (initialOK (boxAt 13 29) (cachedGrid 13 29) base13_29 &&
      basicTree 13 29 base13_29) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_29 : Prepared 13 29 := Or.inr ⟨base13_29,init13_29⟩
def base13_30 : Nat := baseWord 13 30
theorem init13_30 : initialOK (boxAt 13 30) (cachedGrid 13 30) base13_30 = true ∧
    basicTree 13 30 base13_30 = true := by
  have h : (initialOK (boxAt 13 30) (cachedGrid 13 30) base13_30 &&
      basicTree 13 30 base13_30) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_30 : Prepared 13 30 := Or.inr ⟨base13_30,init13_30⟩
def base13_31 : Nat := baseWord 13 31
theorem init13_31 : initialOK (boxAt 13 31) (cachedGrid 13 31) base13_31 = true ∧
    basicTree 13 31 base13_31 = true := by
  have h : (initialOK (boxAt 13 31) (cachedGrid 13 31) base13_31 &&
      basicTree 13 31 base13_31) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_31 : Prepared 13 31 := Or.inr ⟨base13_31,init13_31⟩

end Stage8Universal.D512
