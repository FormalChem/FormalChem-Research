import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_16 : Nat := baseWord 4 16
theorem init4_16 : initialOK (boxAt 4 16) (cachedGrid 4 16) base4_16 = true ∧
    basicTree 4 16 base4_16 = true := by
  have h : (initialOK (boxAt 4 16) (cachedGrid 4 16) base4_16 &&
      basicTree 4 16 base4_16) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_16 : Prepared 4 16 := Or.inr ⟨base4_16,init4_16⟩
def base4_17 : Nat := baseWord 4 17
theorem init4_17 : initialOK (boxAt 4 17) (cachedGrid 4 17) base4_17 = true ∧
    basicTree 4 17 base4_17 = true := by
  have h : (initialOK (boxAt 4 17) (cachedGrid 4 17) base4_17 &&
      basicTree 4 17 base4_17) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_17 : Prepared 4 17 := Or.inr ⟨base4_17,init4_17⟩
def base4_18 : Nat := baseWord 4 18
theorem init4_18 : initialOK (boxAt 4 18) (cachedGrid 4 18) base4_18 = true ∧
    basicTree 4 18 base4_18 = true := by
  have h : (initialOK (boxAt 4 18) (cachedGrid 4 18) base4_18 &&
      basicTree 4 18 base4_18) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_18 : Prepared 4 18 := Or.inr ⟨base4_18,init4_18⟩
def base4_19 : Nat := baseWord 4 19
theorem init4_19 : initialOK (boxAt 4 19) (cachedGrid 4 19) base4_19 = true ∧
    basicTree 4 19 base4_19 = true := by
  have h : (initialOK (boxAt 4 19) (cachedGrid 4 19) base4_19 &&
      basicTree 4 19 base4_19) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_19 : Prepared 4 19 := Or.inr ⟨base4_19,init4_19⟩
def base4_20 : Nat := baseWord 4 20
theorem init4_20 : initialOK (boxAt 4 20) (cachedGrid 4 20) base4_20 = true ∧
    basicTree 4 20 base4_20 = true := by
  have h : (initialOK (boxAt 4 20) (cachedGrid 4 20) base4_20 &&
      basicTree 4 20 base4_20) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_20 : Prepared 4 20 := Or.inr ⟨base4_20,init4_20⟩
def base4_21 : Nat := baseWord 4 21
theorem init4_21 : initialOK (boxAt 4 21) (cachedGrid 4 21) base4_21 = true ∧
    basicTree 4 21 base4_21 = true := by
  have h : (initialOK (boxAt 4 21) (cachedGrid 4 21) base4_21 &&
      basicTree 4 21 base4_21) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_21 : Prepared 4 21 := Or.inr ⟨base4_21,init4_21⟩
def base4_22 : Nat := baseWord 4 22
theorem init4_22 : initialOK (boxAt 4 22) (cachedGrid 4 22) base4_22 = true ∧
    basicTree 4 22 base4_22 = true := by
  have h : (initialOK (boxAt 4 22) (cachedGrid 4 22) base4_22 &&
      basicTree 4 22 base4_22) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_22 : Prepared 4 22 := Or.inr ⟨base4_22,init4_22⟩
def base4_23 : Nat := baseWord 4 23
theorem init4_23 : initialOK (boxAt 4 23) (cachedGrid 4 23) base4_23 = true ∧
    basicTree 4 23 base4_23 = true := by
  have h : (initialOK (boxAt 4 23) (cachedGrid 4 23) base4_23 &&
      basicTree 4 23 base4_23) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_23 : Prepared 4 23 := Or.inr ⟨base4_23,init4_23⟩
def base4_24 : Nat := baseWord 4 24
theorem init4_24 : initialOK (boxAt 4 24) (cachedGrid 4 24) base4_24 = true ∧
    basicTree 4 24 base4_24 = true := by
  have h : (initialOK (boxAt 4 24) (cachedGrid 4 24) base4_24 &&
      basicTree 4 24 base4_24) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_24 : Prepared 4 24 := Or.inr ⟨base4_24,init4_24⟩
def base4_25 : Nat := baseWord 4 25
theorem init4_25 : initialOK (boxAt 4 25) (cachedGrid 4 25) base4_25 = true ∧
    basicTree 4 25 base4_25 = true := by
  have h : (initialOK (boxAt 4 25) (cachedGrid 4 25) base4_25 &&
      basicTree 4 25 base4_25) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_25 : Prepared 4 25 := Or.inr ⟨base4_25,init4_25⟩
def base4_26 : Nat := baseWord 4 26
theorem init4_26 : initialOK (boxAt 4 26) (cachedGrid 4 26) base4_26 = true ∧
    basicTree 4 26 base4_26 = true := by
  have h : (initialOK (boxAt 4 26) (cachedGrid 4 26) base4_26 &&
      basicTree 4 26 base4_26) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_26 : Prepared 4 26 := Or.inr ⟨base4_26,init4_26⟩
def base4_27 : Nat := baseWord 4 27
theorem init4_27 : initialOK (boxAt 4 27) (cachedGrid 4 27) base4_27 = true ∧
    basicTree 4 27 base4_27 = true := by
  have h : (initialOK (boxAt 4 27) (cachedGrid 4 27) base4_27 &&
      basicTree 4 27 base4_27) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_27 : Prepared 4 27 := Or.inr ⟨base4_27,init4_27⟩
def base4_28 : Nat := baseWord 4 28
theorem init4_28 : initialOK (boxAt 4 28) (cachedGrid 4 28) base4_28 = true ∧
    basicTree 4 28 base4_28 = true := by
  have h : (initialOK (boxAt 4 28) (cachedGrid 4 28) base4_28 &&
      basicTree 4 28 base4_28) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_28 : Prepared 4 28 := Or.inr ⟨base4_28,init4_28⟩
def base4_29 : Nat := baseWord 4 29
theorem init4_29 : initialOK (boxAt 4 29) (cachedGrid 4 29) base4_29 = true ∧
    basicTree 4 29 base4_29 = true := by
  have h : (initialOK (boxAt 4 29) (cachedGrid 4 29) base4_29 &&
      basicTree 4 29 base4_29) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_29 : Prepared 4 29 := Or.inr ⟨base4_29,init4_29⟩
def base4_30 : Nat := baseWord 4 30
theorem init4_30 : initialOK (boxAt 4 30) (cachedGrid 4 30) base4_30 = true ∧
    basicTree 4 30 base4_30 = true := by
  have h : (initialOK (boxAt 4 30) (cachedGrid 4 30) base4_30 &&
      basicTree 4 30 base4_30) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_30 : Prepared 4 30 := Or.inr ⟨base4_30,init4_30⟩
def base4_31 : Nat := baseWord 4 31
theorem init4_31 : initialOK (boxAt 4 31) (cachedGrid 4 31) base4_31 = true ∧
    basicTree 4 31 base4_31 = true := by
  have h : (initialOK (boxAt 4 31) (cachedGrid 4 31) base4_31 &&
      basicTree 4 31 base4_31) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_31 : Prepared 4 31 := Or.inr ⟨base4_31,init4_31⟩

end Stage8Universal.D512
