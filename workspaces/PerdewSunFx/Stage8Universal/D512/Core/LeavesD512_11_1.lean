import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_16 : Nat := baseWord 11 16
theorem init11_16 : initialOK (boxAt 11 16) (cachedGrid 11 16) base11_16 = true ∧
    basicTree 11 16 base11_16 = true := by
  have h : (initialOK (boxAt 11 16) (cachedGrid 11 16) base11_16 &&
      basicTree 11 16 base11_16) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_16 : Prepared 11 16 := Or.inr ⟨base11_16,init11_16⟩
def base11_17 : Nat := baseWord 11 17
theorem init11_17 : initialOK (boxAt 11 17) (cachedGrid 11 17) base11_17 = true ∧
    basicTree 11 17 base11_17 = true := by
  have h : (initialOK (boxAt 11 17) (cachedGrid 11 17) base11_17 &&
      basicTree 11 17 base11_17) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_17 : Prepared 11 17 := Or.inr ⟨base11_17,init11_17⟩
def base11_18 : Nat := baseWord 11 18
theorem init11_18 : initialOK (boxAt 11 18) (cachedGrid 11 18) base11_18 = true ∧
    basicTree 11 18 base11_18 = true := by
  have h : (initialOK (boxAt 11 18) (cachedGrid 11 18) base11_18 &&
      basicTree 11 18 base11_18) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_18 : Prepared 11 18 := Or.inr ⟨base11_18,init11_18⟩
def base11_19 : Nat := baseWord 11 19
theorem init11_19 : initialOK (boxAt 11 19) (cachedGrid 11 19) base11_19 = true ∧
    basicTree 11 19 base11_19 = true := by
  have h : (initialOK (boxAt 11 19) (cachedGrid 11 19) base11_19 &&
      basicTree 11 19 base11_19) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_19 : Prepared 11 19 := Or.inr ⟨base11_19,init11_19⟩
def base11_20 : Nat := baseWord 11 20
theorem init11_20 : initialOK (boxAt 11 20) (cachedGrid 11 20) base11_20 = true ∧
    basicTree 11 20 base11_20 = true := by
  have h : (initialOK (boxAt 11 20) (cachedGrid 11 20) base11_20 &&
      basicTree 11 20 base11_20) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_20 : Prepared 11 20 := Or.inr ⟨base11_20,init11_20⟩
def base11_21 : Nat := baseWord 11 21
theorem init11_21 : initialOK (boxAt 11 21) (cachedGrid 11 21) base11_21 = true ∧
    basicTree 11 21 base11_21 = true := by
  have h : (initialOK (boxAt 11 21) (cachedGrid 11 21) base11_21 &&
      basicTree 11 21 base11_21) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_21 : Prepared 11 21 := Or.inr ⟨base11_21,init11_21⟩
def base11_22 : Nat := baseWord 11 22
theorem init11_22 : initialOK (boxAt 11 22) (cachedGrid 11 22) base11_22 = true ∧
    basicTree 11 22 base11_22 = true := by
  have h : (initialOK (boxAt 11 22) (cachedGrid 11 22) base11_22 &&
      basicTree 11 22 base11_22) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_22 : Prepared 11 22 := Or.inr ⟨base11_22,init11_22⟩
def base11_23 : Nat := baseWord 11 23
theorem init11_23 : initialOK (boxAt 11 23) (cachedGrid 11 23) base11_23 = true ∧
    basicTree 11 23 base11_23 = true := by
  have h : (initialOK (boxAt 11 23) (cachedGrid 11 23) base11_23 &&
      basicTree 11 23 base11_23) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_23 : Prepared 11 23 := Or.inr ⟨base11_23,init11_23⟩
def base11_24 : Nat := baseWord 11 24
theorem init11_24 : initialOK (boxAt 11 24) (cachedGrid 11 24) base11_24 = true ∧
    basicTree 11 24 base11_24 = true := by
  have h : (initialOK (boxAt 11 24) (cachedGrid 11 24) base11_24 &&
      basicTree 11 24 base11_24) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_24 : Prepared 11 24 := Or.inr ⟨base11_24,init11_24⟩
def base11_25 : Nat := baseWord 11 25
theorem init11_25 : initialOK (boxAt 11 25) (cachedGrid 11 25) base11_25 = true ∧
    basicTree 11 25 base11_25 = true := by
  have h : (initialOK (boxAt 11 25) (cachedGrid 11 25) base11_25 &&
      basicTree 11 25 base11_25) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_25 : Prepared 11 25 := Or.inr ⟨base11_25,init11_25⟩
def base11_26 : Nat := baseWord 11 26
theorem init11_26 : initialOK (boxAt 11 26) (cachedGrid 11 26) base11_26 = true ∧
    basicTree 11 26 base11_26 = true := by
  have h : (initialOK (boxAt 11 26) (cachedGrid 11 26) base11_26 &&
      basicTree 11 26 base11_26) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_26 : Prepared 11 26 := Or.inr ⟨base11_26,init11_26⟩
def base11_27 : Nat := baseWord 11 27
theorem init11_27 : initialOK (boxAt 11 27) (cachedGrid 11 27) base11_27 = true ∧
    basicTree 11 27 base11_27 = true := by
  have h : (initialOK (boxAt 11 27) (cachedGrid 11 27) base11_27 &&
      basicTree 11 27 base11_27) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_27 : Prepared 11 27 := Or.inr ⟨base11_27,init11_27⟩
def base11_28 : Nat := baseWord 11 28
theorem init11_28 : initialOK (boxAt 11 28) (cachedGrid 11 28) base11_28 = true ∧
    basicTree 11 28 base11_28 = true := by
  have h : (initialOK (boxAt 11 28) (cachedGrid 11 28) base11_28 &&
      basicTree 11 28 base11_28) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_28 : Prepared 11 28 := Or.inr ⟨base11_28,init11_28⟩
def base11_29 : Nat := baseWord 11 29
theorem init11_29 : initialOK (boxAt 11 29) (cachedGrid 11 29) base11_29 = true ∧
    basicTree 11 29 base11_29 = true := by
  have h : (initialOK (boxAt 11 29) (cachedGrid 11 29) base11_29 &&
      basicTree 11 29 base11_29) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_29 : Prepared 11 29 := Or.inr ⟨base11_29,init11_29⟩
def base11_30 : Nat := baseWord 11 30
theorem init11_30 : initialOK (boxAt 11 30) (cachedGrid 11 30) base11_30 = true ∧
    basicTree 11 30 base11_30 = true := by
  have h : (initialOK (boxAt 11 30) (cachedGrid 11 30) base11_30 &&
      basicTree 11 30 base11_30) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_30 : Prepared 11 30 := Or.inr ⟨base11_30,init11_30⟩
def base11_31 : Nat := baseWord 11 31
theorem init11_31 : initialOK (boxAt 11 31) (cachedGrid 11 31) base11_31 = true ∧
    basicTree 11 31 base11_31 = true := by
  have h : (initialOK (boxAt 11 31) (cachedGrid 11 31) base11_31 &&
      basicTree 11 31 base11_31) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_31 : Prepared 11 31 := Or.inr ⟨base11_31,init11_31⟩

end Stage8Universal.D512
