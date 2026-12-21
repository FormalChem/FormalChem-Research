import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base79_16 : Nat := baseWord 79 16
theorem init79_16 : initialOK (boxAt 79 16) (cachedGrid 79 16) base79_16 = true ∧
    basicTree 79 16 base79_16 = true := by
  have h : (initialOK (boxAt 79 16) (cachedGrid 79 16) base79_16 &&
      basicTree 79 16 base79_16) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_16 : Prepared 79 16 := Or.inr ⟨base79_16,init79_16⟩
def base79_17 : Nat := baseWord 79 17
theorem init79_17 : initialOK (boxAt 79 17) (cachedGrid 79 17) base79_17 = true ∧
    basicTree 79 17 base79_17 = true := by
  have h : (initialOK (boxAt 79 17) (cachedGrid 79 17) base79_17 &&
      basicTree 79 17 base79_17) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_17 : Prepared 79 17 := Or.inr ⟨base79_17,init79_17⟩
def base79_18 : Nat := baseWord 79 18
theorem init79_18 : initialOK (boxAt 79 18) (cachedGrid 79 18) base79_18 = true ∧
    basicTree 79 18 base79_18 = true := by
  have h : (initialOK (boxAt 79 18) (cachedGrid 79 18) base79_18 &&
      basicTree 79 18 base79_18) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_18 : Prepared 79 18 := Or.inr ⟨base79_18,init79_18⟩
def base79_19 : Nat := baseWord 79 19
theorem init79_19 : initialOK (boxAt 79 19) (cachedGrid 79 19) base79_19 = true ∧
    basicTree 79 19 base79_19 = true := by
  have h : (initialOK (boxAt 79 19) (cachedGrid 79 19) base79_19 &&
      basicTree 79 19 base79_19) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_19 : Prepared 79 19 := Or.inr ⟨base79_19,init79_19⟩
def base79_20 : Nat := baseWord 79 20
theorem init79_20 : initialOK (boxAt 79 20) (cachedGrid 79 20) base79_20 = true ∧
    basicTree 79 20 base79_20 = true := by
  have h : (initialOK (boxAt 79 20) (cachedGrid 79 20) base79_20 &&
      basicTree 79 20 base79_20) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_20 : Prepared 79 20 := Or.inr ⟨base79_20,init79_20⟩
def base79_21 : Nat := baseWord 79 21
theorem init79_21 : initialOK (boxAt 79 21) (cachedGrid 79 21) base79_21 = true ∧
    basicTree 79 21 base79_21 = true := by
  have h : (initialOK (boxAt 79 21) (cachedGrid 79 21) base79_21 &&
      basicTree 79 21 base79_21) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_21 : Prepared 79 21 := Or.inr ⟨base79_21,init79_21⟩
def base79_22 : Nat := baseWord 79 22
theorem init79_22 : initialOK (boxAt 79 22) (cachedGrid 79 22) base79_22 = true ∧
    basicTree 79 22 base79_22 = true := by
  have h : (initialOK (boxAt 79 22) (cachedGrid 79 22) base79_22 &&
      basicTree 79 22 base79_22) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_22 : Prepared 79 22 := Or.inr ⟨base79_22,init79_22⟩
def base79_23 : Nat := baseWord 79 23
theorem init79_23 : initialOK (boxAt 79 23) (cachedGrid 79 23) base79_23 = true ∧
    basicTree 79 23 base79_23 = true := by
  have h : (initialOK (boxAt 79 23) (cachedGrid 79 23) base79_23 &&
      basicTree 79 23 base79_23) = true := by
    rw [basicTree, treeAt_row 79 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep79_23 : Prepared 79 23 := Or.inr ⟨base79_23,init79_23⟩
theorem prep79_24 : Prepared 79 24 := Or.inl (by decide +kernel)
theorem prep79_25 : Prepared 79 25 := Or.inl (by decide +kernel)
theorem prep79_26 : Prepared 79 26 := Or.inl (by decide +kernel)
theorem prep79_27 : Prepared 79 27 := Or.inl (by decide +kernel)
theorem prep79_28 : Prepared 79 28 := Or.inl (by decide +kernel)
theorem prep79_29 : Prepared 79 29 := Or.inl (by decide +kernel)
theorem prep79_30 : Prepared 79 30 := Or.inl (by decide +kernel)
theorem prep79_31 : Prepared 79 31 := Or.inl (by decide +kernel)

end Stage8Universal.D512
