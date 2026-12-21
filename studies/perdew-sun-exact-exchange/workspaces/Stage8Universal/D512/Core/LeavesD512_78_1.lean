import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base78_16 : Nat := baseWord 78 16
theorem init78_16 : initialOK (boxAt 78 16) (cachedGrid 78 16) base78_16 = true ∧
    basicTree 78 16 base78_16 = true := by
  have h : (initialOK (boxAt 78 16) (cachedGrid 78 16) base78_16 &&
      basicTree 78 16 base78_16) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_16 : Prepared 78 16 := Or.inr ⟨base78_16,init78_16⟩
def base78_17 : Nat := baseWord 78 17
theorem init78_17 : initialOK (boxAt 78 17) (cachedGrid 78 17) base78_17 = true ∧
    basicTree 78 17 base78_17 = true := by
  have h : (initialOK (boxAt 78 17) (cachedGrid 78 17) base78_17 &&
      basicTree 78 17 base78_17) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_17 : Prepared 78 17 := Or.inr ⟨base78_17,init78_17⟩
def base78_18 : Nat := baseWord 78 18
theorem init78_18 : initialOK (boxAt 78 18) (cachedGrid 78 18) base78_18 = true ∧
    basicTree 78 18 base78_18 = true := by
  have h : (initialOK (boxAt 78 18) (cachedGrid 78 18) base78_18 &&
      basicTree 78 18 base78_18) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_18 : Prepared 78 18 := Or.inr ⟨base78_18,init78_18⟩
def base78_19 : Nat := baseWord 78 19
theorem init78_19 : initialOK (boxAt 78 19) (cachedGrid 78 19) base78_19 = true ∧
    basicTree 78 19 base78_19 = true := by
  have h : (initialOK (boxAt 78 19) (cachedGrid 78 19) base78_19 &&
      basicTree 78 19 base78_19) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_19 : Prepared 78 19 := Or.inr ⟨base78_19,init78_19⟩
def base78_20 : Nat := baseWord 78 20
theorem init78_20 : initialOK (boxAt 78 20) (cachedGrid 78 20) base78_20 = true ∧
    basicTree 78 20 base78_20 = true := by
  have h : (initialOK (boxAt 78 20) (cachedGrid 78 20) base78_20 &&
      basicTree 78 20 base78_20) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_20 : Prepared 78 20 := Or.inr ⟨base78_20,init78_20⟩
def base78_21 : Nat := baseWord 78 21
theorem init78_21 : initialOK (boxAt 78 21) (cachedGrid 78 21) base78_21 = true ∧
    basicTree 78 21 base78_21 = true := by
  have h : (initialOK (boxAt 78 21) (cachedGrid 78 21) base78_21 &&
      basicTree 78 21 base78_21) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_21 : Prepared 78 21 := Or.inr ⟨base78_21,init78_21⟩
def base78_22 : Nat := baseWord 78 22
theorem init78_22 : initialOK (boxAt 78 22) (cachedGrid 78 22) base78_22 = true ∧
    basicTree 78 22 base78_22 = true := by
  have h : (initialOK (boxAt 78 22) (cachedGrid 78 22) base78_22 &&
      basicTree 78 22 base78_22) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_22 : Prepared 78 22 := Or.inr ⟨base78_22,init78_22⟩
def base78_23 : Nat := baseWord 78 23
theorem init78_23 : initialOK (boxAt 78 23) (cachedGrid 78 23) base78_23 = true ∧
    basicTree 78 23 base78_23 = true := by
  have h : (initialOK (boxAt 78 23) (cachedGrid 78 23) base78_23 &&
      basicTree 78 23 base78_23) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_23 : Prepared 78 23 := Or.inr ⟨base78_23,init78_23⟩
def base78_24 : Nat := baseWord 78 24
theorem init78_24 : initialOK (boxAt 78 24) (cachedGrid 78 24) base78_24 = true ∧
    basicTree 78 24 base78_24 = true := by
  have h : (initialOK (boxAt 78 24) (cachedGrid 78 24) base78_24 &&
      basicTree 78 24 base78_24) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_24 : Prepared 78 24 := Or.inr ⟨base78_24,init78_24⟩
def base78_25 : Nat := baseWord 78 25
theorem init78_25 : initialOK (boxAt 78 25) (cachedGrid 78 25) base78_25 = true ∧
    basicTree 78 25 base78_25 = true := by
  have h : (initialOK (boxAt 78 25) (cachedGrid 78 25) base78_25 &&
      basicTree 78 25 base78_25) = true := by
    rw [basicTree, treeAt_row 78 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep78_25 : Prepared 78 25 := Or.inr ⟨base78_25,init78_25⟩
theorem prep78_26 : Prepared 78 26 := Or.inl (by decide +kernel)
theorem prep78_27 : Prepared 78 27 := Or.inl (by decide +kernel)
theorem prep78_28 : Prepared 78 28 := Or.inl (by decide +kernel)
theorem prep78_29 : Prepared 78 29 := Or.inl (by decide +kernel)
theorem prep78_30 : Prepared 78 30 := Or.inl (by decide +kernel)
theorem prep78_31 : Prepared 78 31 := Or.inl (by decide +kernel)

end Stage8Universal.D512
