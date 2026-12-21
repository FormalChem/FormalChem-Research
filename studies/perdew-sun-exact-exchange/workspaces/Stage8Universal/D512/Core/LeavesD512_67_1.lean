import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base67_16 : Nat := baseWord 67 16
theorem init67_16 : initialOK (boxAt 67 16) (cachedGrid 67 16) base67_16 = true ∧
    basicTree 67 16 base67_16 = true := by
  have h : (initialOK (boxAt 67 16) (cachedGrid 67 16) base67_16 &&
      basicTree 67 16 base67_16) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_16 : Prepared 67 16 := Or.inr ⟨base67_16,init67_16⟩
def base67_17 : Nat := baseWord 67 17
theorem init67_17 : initialOK (boxAt 67 17) (cachedGrid 67 17) base67_17 = true ∧
    basicTree 67 17 base67_17 = true := by
  have h : (initialOK (boxAt 67 17) (cachedGrid 67 17) base67_17 &&
      basicTree 67 17 base67_17) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_17 : Prepared 67 17 := Or.inr ⟨base67_17,init67_17⟩
def base67_18 : Nat := baseWord 67 18
theorem init67_18 : initialOK (boxAt 67 18) (cachedGrid 67 18) base67_18 = true ∧
    basicTree 67 18 base67_18 = true := by
  have h : (initialOK (boxAt 67 18) (cachedGrid 67 18) base67_18 &&
      basicTree 67 18 base67_18) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_18 : Prepared 67 18 := Or.inr ⟨base67_18,init67_18⟩
def base67_19 : Nat := baseWord 67 19
theorem init67_19 : initialOK (boxAt 67 19) (cachedGrid 67 19) base67_19 = true ∧
    basicTree 67 19 base67_19 = true := by
  have h : (initialOK (boxAt 67 19) (cachedGrid 67 19) base67_19 &&
      basicTree 67 19 base67_19) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_19 : Prepared 67 19 := Or.inr ⟨base67_19,init67_19⟩
def base67_20 : Nat := baseWord 67 20
theorem init67_20 : initialOK (boxAt 67 20) (cachedGrid 67 20) base67_20 = true ∧
    basicTree 67 20 base67_20 = true := by
  have h : (initialOK (boxAt 67 20) (cachedGrid 67 20) base67_20 &&
      basicTree 67 20 base67_20) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_20 : Prepared 67 20 := Or.inr ⟨base67_20,init67_20⟩
def base67_21 : Nat := baseWord 67 21
theorem init67_21 : initialOK (boxAt 67 21) (cachedGrid 67 21) base67_21 = true ∧
    basicTree 67 21 base67_21 = true := by
  have h : (initialOK (boxAt 67 21) (cachedGrid 67 21) base67_21 &&
      basicTree 67 21 base67_21) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_21 : Prepared 67 21 := Or.inr ⟨base67_21,init67_21⟩
def base67_22 : Nat := baseWord 67 22
theorem init67_22 : initialOK (boxAt 67 22) (cachedGrid 67 22) base67_22 = true ∧
    basicTree 67 22 base67_22 = true := by
  have h : (initialOK (boxAt 67 22) (cachedGrid 67 22) base67_22 &&
      basicTree 67 22 base67_22) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_22 : Prepared 67 22 := Or.inr ⟨base67_22,init67_22⟩
def base67_23 : Nat := baseWord 67 23
theorem init67_23 : initialOK (boxAt 67 23) (cachedGrid 67 23) base67_23 = true ∧
    basicTree 67 23 base67_23 = true := by
  have h : (initialOK (boxAt 67 23) (cachedGrid 67 23) base67_23 &&
      basicTree 67 23 base67_23) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_23 : Prepared 67 23 := Or.inr ⟨base67_23,init67_23⟩
def base67_24 : Nat := baseWord 67 24
theorem init67_24 : initialOK (boxAt 67 24) (cachedGrid 67 24) base67_24 = true ∧
    basicTree 67 24 base67_24 = true := by
  have h : (initialOK (boxAt 67 24) (cachedGrid 67 24) base67_24 &&
      basicTree 67 24 base67_24) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_24 : Prepared 67 24 := Or.inr ⟨base67_24,init67_24⟩
def base67_25 : Nat := baseWord 67 25
theorem init67_25 : initialOK (boxAt 67 25) (cachedGrid 67 25) base67_25 = true ∧
    basicTree 67 25 base67_25 = true := by
  have h : (initialOK (boxAt 67 25) (cachedGrid 67 25) base67_25 &&
      basicTree 67 25 base67_25) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_25 : Prepared 67 25 := Or.inr ⟨base67_25,init67_25⟩
def base67_26 : Nat := baseWord 67 26
theorem init67_26 : initialOK (boxAt 67 26) (cachedGrid 67 26) base67_26 = true ∧
    basicTree 67 26 base67_26 = true := by
  have h : (initialOK (boxAt 67 26) (cachedGrid 67 26) base67_26 &&
      basicTree 67 26 base67_26) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_26 : Prepared 67 26 := Or.inr ⟨base67_26,init67_26⟩
def base67_27 : Nat := baseWord 67 27
theorem init67_27 : initialOK (boxAt 67 27) (cachedGrid 67 27) base67_27 = true ∧
    basicTree 67 27 base67_27 = true := by
  have h : (initialOK (boxAt 67 27) (cachedGrid 67 27) base67_27 &&
      basicTree 67 27 base67_27) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_27 : Prepared 67 27 := Or.inr ⟨base67_27,init67_27⟩
def base67_28 : Nat := baseWord 67 28
theorem init67_28 : initialOK (boxAt 67 28) (cachedGrid 67 28) base67_28 = true ∧
    basicTree 67 28 base67_28 = true := by
  have h : (initialOK (boxAt 67 28) (cachedGrid 67 28) base67_28 &&
      basicTree 67 28 base67_28) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_28 : Prepared 67 28 := Or.inr ⟨base67_28,init67_28⟩
def base67_29 : Nat := baseWord 67 29
theorem init67_29 : initialOK (boxAt 67 29) (cachedGrid 67 29) base67_29 = true ∧
    basicTree 67 29 base67_29 = true := by
  have h : (initialOK (boxAt 67 29) (cachedGrid 67 29) base67_29 &&
      basicTree 67 29 base67_29) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_29 : Prepared 67 29 := Or.inr ⟨base67_29,init67_29⟩
def base67_30 : Nat := baseWord 67 30
theorem init67_30 : initialOK (boxAt 67 30) (cachedGrid 67 30) base67_30 = true ∧
    basicTree 67 30 base67_30 = true := by
  have h : (initialOK (boxAt 67 30) (cachedGrid 67 30) base67_30 &&
      basicTree 67 30 base67_30) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_30 : Prepared 67 30 := Or.inr ⟨base67_30,init67_30⟩
def base67_31 : Nat := baseWord 67 31
theorem init67_31 : initialOK (boxAt 67 31) (cachedGrid 67 31) base67_31 = true ∧
    basicTree 67 31 base67_31 = true := by
  have h : (initialOK (boxAt 67 31) (cachedGrid 67 31) base67_31 &&
      basicTree 67 31 base67_31) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_31 : Prepared 67 31 := Or.inr ⟨base67_31,init67_31⟩

end Stage8Universal.D512
