import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base24_16 : Nat := baseWord 24 16
theorem init24_16 : initialOK (boxAt 24 16) (cachedGrid 24 16) base24_16 = true ∧
    basicTree 24 16 base24_16 = true := by
  have h : (initialOK (boxAt 24 16) (cachedGrid 24 16) base24_16 &&
      basicTree 24 16 base24_16) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_16 : Prepared 24 16 := Or.inr ⟨base24_16,init24_16⟩
def base24_17 : Nat := baseWord 24 17
theorem init24_17 : initialOK (boxAt 24 17) (cachedGrid 24 17) base24_17 = true ∧
    basicTree 24 17 base24_17 = true := by
  have h : (initialOK (boxAt 24 17) (cachedGrid 24 17) base24_17 &&
      basicTree 24 17 base24_17) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_17 : Prepared 24 17 := Or.inr ⟨base24_17,init24_17⟩
def base24_18 : Nat := baseWord 24 18
theorem init24_18 : initialOK (boxAt 24 18) (cachedGrid 24 18) base24_18 = true ∧
    basicTree 24 18 base24_18 = true := by
  have h : (initialOK (boxAt 24 18) (cachedGrid 24 18) base24_18 &&
      basicTree 24 18 base24_18) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_18 : Prepared 24 18 := Or.inr ⟨base24_18,init24_18⟩
def base24_19 : Nat := baseWord 24 19
theorem init24_19 : initialOK (boxAt 24 19) (cachedGrid 24 19) base24_19 = true ∧
    basicTree 24 19 base24_19 = true := by
  have h : (initialOK (boxAt 24 19) (cachedGrid 24 19) base24_19 &&
      basicTree 24 19 base24_19) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_19 : Prepared 24 19 := Or.inr ⟨base24_19,init24_19⟩
def base24_20 : Nat := baseWord 24 20
theorem init24_20 : initialOK (boxAt 24 20) (cachedGrid 24 20) base24_20 = true ∧
    basicTree 24 20 base24_20 = true := by
  have h : (initialOK (boxAt 24 20) (cachedGrid 24 20) base24_20 &&
      basicTree 24 20 base24_20) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_20 : Prepared 24 20 := Or.inr ⟨base24_20,init24_20⟩
def base24_21 : Nat := baseWord 24 21
theorem init24_21 : initialOK (boxAt 24 21) (cachedGrid 24 21) base24_21 = true ∧
    basicTree 24 21 base24_21 = true := by
  have h : (initialOK (boxAt 24 21) (cachedGrid 24 21) base24_21 &&
      basicTree 24 21 base24_21) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_21 : Prepared 24 21 := Or.inr ⟨base24_21,init24_21⟩
def base24_22 : Nat := baseWord 24 22
theorem init24_22 : initialOK (boxAt 24 22) (cachedGrid 24 22) base24_22 = true ∧
    basicTree 24 22 base24_22 = true := by
  have h : (initialOK (boxAt 24 22) (cachedGrid 24 22) base24_22 &&
      basicTree 24 22 base24_22) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_22 : Prepared 24 22 := Or.inr ⟨base24_22,init24_22⟩
def base24_23 : Nat := baseWord 24 23
theorem init24_23 : initialOK (boxAt 24 23) (cachedGrid 24 23) base24_23 = true ∧
    basicTree 24 23 base24_23 = true := by
  have h : (initialOK (boxAt 24 23) (cachedGrid 24 23) base24_23 &&
      basicTree 24 23 base24_23) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_23 : Prepared 24 23 := Or.inr ⟨base24_23,init24_23⟩
def base24_24 : Nat := baseWord 24 24
theorem init24_24 : initialOK (boxAt 24 24) (cachedGrid 24 24) base24_24 = true ∧
    basicTree 24 24 base24_24 = true := by
  have h : (initialOK (boxAt 24 24) (cachedGrid 24 24) base24_24 &&
      basicTree 24 24 base24_24) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_24 : Prepared 24 24 := Or.inr ⟨base24_24,init24_24⟩
def base24_25 : Nat := baseWord 24 25
theorem init24_25 : initialOK (boxAt 24 25) (cachedGrid 24 25) base24_25 = true ∧
    basicTree 24 25 base24_25 = true := by
  have h : (initialOK (boxAt 24 25) (cachedGrid 24 25) base24_25 &&
      basicTree 24 25 base24_25) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_25 : Prepared 24 25 := Or.inr ⟨base24_25,init24_25⟩
def base24_26 : Nat := baseWord 24 26
theorem init24_26 : initialOK (boxAt 24 26) (cachedGrid 24 26) base24_26 = true ∧
    basicTree 24 26 base24_26 = true := by
  have h : (initialOK (boxAt 24 26) (cachedGrid 24 26) base24_26 &&
      basicTree 24 26 base24_26) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_26 : Prepared 24 26 := Or.inr ⟨base24_26,init24_26⟩
def base24_27 : Nat := baseWord 24 27
theorem init24_27 : initialOK (boxAt 24 27) (cachedGrid 24 27) base24_27 = true ∧
    basicTree 24 27 base24_27 = true := by
  have h : (initialOK (boxAt 24 27) (cachedGrid 24 27) base24_27 &&
      basicTree 24 27 base24_27) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_27 : Prepared 24 27 := Or.inr ⟨base24_27,init24_27⟩
def base24_28 : Nat := baseWord 24 28
theorem init24_28 : initialOK (boxAt 24 28) (cachedGrid 24 28) base24_28 = true ∧
    basicTree 24 28 base24_28 = true := by
  have h : (initialOK (boxAt 24 28) (cachedGrid 24 28) base24_28 &&
      basicTree 24 28 base24_28) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_28 : Prepared 24 28 := Or.inr ⟨base24_28,init24_28⟩
def base24_29 : Nat := baseWord 24 29
theorem init24_29 : initialOK (boxAt 24 29) (cachedGrid 24 29) base24_29 = true ∧
    basicTree 24 29 base24_29 = true := by
  have h : (initialOK (boxAt 24 29) (cachedGrid 24 29) base24_29 &&
      basicTree 24 29 base24_29) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_29 : Prepared 24 29 := Or.inr ⟨base24_29,init24_29⟩
def base24_30 : Nat := baseWord 24 30
theorem init24_30 : initialOK (boxAt 24 30) (cachedGrid 24 30) base24_30 = true ∧
    basicTree 24 30 base24_30 = true := by
  have h : (initialOK (boxAt 24 30) (cachedGrid 24 30) base24_30 &&
      basicTree 24 30 base24_30) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_30 : Prepared 24 30 := Or.inr ⟨base24_30,init24_30⟩
def base24_31 : Nat := baseWord 24 31
theorem init24_31 : initialOK (boxAt 24 31) (cachedGrid 24 31) base24_31 = true ∧
    basicTree 24 31 base24_31 = true := by
  have h : (initialOK (boxAt 24 31) (cachedGrid 24 31) base24_31 &&
      basicTree 24 31 base24_31) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_31 : Prepared 24 31 := Or.inr ⟨base24_31,init24_31⟩

end Stage8Universal.D512
