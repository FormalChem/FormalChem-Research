import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base54_16 : Nat := baseWord 54 16
theorem init54_16 : initialOK (boxAt 54 16) (cachedGrid 54 16) base54_16 = true ∧
    basicTree 54 16 base54_16 = true := by
  have h : (initialOK (boxAt 54 16) (cachedGrid 54 16) base54_16 &&
      basicTree 54 16 base54_16) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_16 : Prepared 54 16 := Or.inr ⟨base54_16,init54_16⟩
def base54_17 : Nat := baseWord 54 17
theorem init54_17 : initialOK (boxAt 54 17) (cachedGrid 54 17) base54_17 = true ∧
    basicTree 54 17 base54_17 = true := by
  have h : (initialOK (boxAt 54 17) (cachedGrid 54 17) base54_17 &&
      basicTree 54 17 base54_17) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_17 : Prepared 54 17 := Or.inr ⟨base54_17,init54_17⟩
def base54_18 : Nat := baseWord 54 18
theorem init54_18 : initialOK (boxAt 54 18) (cachedGrid 54 18) base54_18 = true ∧
    basicTree 54 18 base54_18 = true := by
  have h : (initialOK (boxAt 54 18) (cachedGrid 54 18) base54_18 &&
      basicTree 54 18 base54_18) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_18 : Prepared 54 18 := Or.inr ⟨base54_18,init54_18⟩
def base54_19 : Nat := baseWord 54 19
theorem init54_19 : initialOK (boxAt 54 19) (cachedGrid 54 19) base54_19 = true ∧
    basicTree 54 19 base54_19 = true := by
  have h : (initialOK (boxAt 54 19) (cachedGrid 54 19) base54_19 &&
      basicTree 54 19 base54_19) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_19 : Prepared 54 19 := Or.inr ⟨base54_19,init54_19⟩
def base54_20 : Nat := baseWord 54 20
theorem init54_20 : initialOK (boxAt 54 20) (cachedGrid 54 20) base54_20 = true ∧
    basicTree 54 20 base54_20 = true := by
  have h : (initialOK (boxAt 54 20) (cachedGrid 54 20) base54_20 &&
      basicTree 54 20 base54_20) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_20 : Prepared 54 20 := Or.inr ⟨base54_20,init54_20⟩
def base54_21 : Nat := baseWord 54 21
theorem init54_21 : initialOK (boxAt 54 21) (cachedGrid 54 21) base54_21 = true ∧
    basicTree 54 21 base54_21 = true := by
  have h : (initialOK (boxAt 54 21) (cachedGrid 54 21) base54_21 &&
      basicTree 54 21 base54_21) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_21 : Prepared 54 21 := Or.inr ⟨base54_21,init54_21⟩
def base54_22 : Nat := baseWord 54 22
theorem init54_22 : initialOK (boxAt 54 22) (cachedGrid 54 22) base54_22 = true ∧
    basicTree 54 22 base54_22 = true := by
  have h : (initialOK (boxAt 54 22) (cachedGrid 54 22) base54_22 &&
      basicTree 54 22 base54_22) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_22 : Prepared 54 22 := Or.inr ⟨base54_22,init54_22⟩
def base54_23 : Nat := baseWord 54 23
theorem init54_23 : initialOK (boxAt 54 23) (cachedGrid 54 23) base54_23 = true ∧
    basicTree 54 23 base54_23 = true := by
  have h : (initialOK (boxAt 54 23) (cachedGrid 54 23) base54_23 &&
      basicTree 54 23 base54_23) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_23 : Prepared 54 23 := Or.inr ⟨base54_23,init54_23⟩
def base54_24 : Nat := baseWord 54 24
theorem init54_24 : initialOK (boxAt 54 24) (cachedGrid 54 24) base54_24 = true ∧
    basicTree 54 24 base54_24 = true := by
  have h : (initialOK (boxAt 54 24) (cachedGrid 54 24) base54_24 &&
      basicTree 54 24 base54_24) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_24 : Prepared 54 24 := Or.inr ⟨base54_24,init54_24⟩
def base54_25 : Nat := baseWord 54 25
theorem init54_25 : initialOK (boxAt 54 25) (cachedGrid 54 25) base54_25 = true ∧
    basicTree 54 25 base54_25 = true := by
  have h : (initialOK (boxAt 54 25) (cachedGrid 54 25) base54_25 &&
      basicTree 54 25 base54_25) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_25 : Prepared 54 25 := Or.inr ⟨base54_25,init54_25⟩
def base54_26 : Nat := baseWord 54 26
theorem init54_26 : initialOK (boxAt 54 26) (cachedGrid 54 26) base54_26 = true ∧
    basicTree 54 26 base54_26 = true := by
  have h : (initialOK (boxAt 54 26) (cachedGrid 54 26) base54_26 &&
      basicTree 54 26 base54_26) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_26 : Prepared 54 26 := Or.inr ⟨base54_26,init54_26⟩
def base54_27 : Nat := baseWord 54 27
theorem init54_27 : initialOK (boxAt 54 27) (cachedGrid 54 27) base54_27 = true ∧
    basicTree 54 27 base54_27 = true := by
  have h : (initialOK (boxAt 54 27) (cachedGrid 54 27) base54_27 &&
      basicTree 54 27 base54_27) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_27 : Prepared 54 27 := Or.inr ⟨base54_27,init54_27⟩
def base54_28 : Nat := baseWord 54 28
theorem init54_28 : initialOK (boxAt 54 28) (cachedGrid 54 28) base54_28 = true ∧
    basicTree 54 28 base54_28 = true := by
  have h : (initialOK (boxAt 54 28) (cachedGrid 54 28) base54_28 &&
      basicTree 54 28 base54_28) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_28 : Prepared 54 28 := Or.inr ⟨base54_28,init54_28⟩
def base54_29 : Nat := baseWord 54 29
theorem init54_29 : initialOK (boxAt 54 29) (cachedGrid 54 29) base54_29 = true ∧
    basicTree 54 29 base54_29 = true := by
  have h : (initialOK (boxAt 54 29) (cachedGrid 54 29) base54_29 &&
      basicTree 54 29 base54_29) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_29 : Prepared 54 29 := Or.inr ⟨base54_29,init54_29⟩
def base54_30 : Nat := baseWord 54 30
theorem init54_30 : initialOK (boxAt 54 30) (cachedGrid 54 30) base54_30 = true ∧
    basicTree 54 30 base54_30 = true := by
  have h : (initialOK (boxAt 54 30) (cachedGrid 54 30) base54_30 &&
      basicTree 54 30 base54_30) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_30 : Prepared 54 30 := Or.inr ⟨base54_30,init54_30⟩
def base54_31 : Nat := baseWord 54 31
theorem init54_31 : initialOK (boxAt 54 31) (cachedGrid 54 31) base54_31 = true ∧
    basicTree 54 31 base54_31 = true := by
  have h : (initialOK (boxAt 54 31) (cachedGrid 54 31) base54_31 &&
      basicTree 54 31 base54_31) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_31 : Prepared 54 31 := Or.inr ⟨base54_31,init54_31⟩

end Stage8Universal.D512
