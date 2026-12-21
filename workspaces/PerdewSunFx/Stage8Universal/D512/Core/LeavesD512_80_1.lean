import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base80_16 : Nat := baseWord 80 16
theorem init80_16 : initialOK (boxAt 80 16) (cachedGrid 80 16) base80_16 = true ∧
    basicTree 80 16 base80_16 = true := by
  have h : (initialOK (boxAt 80 16) (cachedGrid 80 16) base80_16 &&
      basicTree 80 16 base80_16) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_16 : Prepared 80 16 := Or.inr ⟨base80_16,init80_16⟩
def base80_17 : Nat := baseWord 80 17
theorem init80_17 : initialOK (boxAt 80 17) (cachedGrid 80 17) base80_17 = true ∧
    basicTree 80 17 base80_17 = true := by
  have h : (initialOK (boxAt 80 17) (cachedGrid 80 17) base80_17 &&
      basicTree 80 17 base80_17) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_17 : Prepared 80 17 := Or.inr ⟨base80_17,init80_17⟩
def base80_18 : Nat := baseWord 80 18
theorem init80_18 : initialOK (boxAt 80 18) (cachedGrid 80 18) base80_18 = true ∧
    basicTree 80 18 base80_18 = true := by
  have h : (initialOK (boxAt 80 18) (cachedGrid 80 18) base80_18 &&
      basicTree 80 18 base80_18) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_18 : Prepared 80 18 := Or.inr ⟨base80_18,init80_18⟩
def base80_19 : Nat := baseWord 80 19
theorem init80_19 : initialOK (boxAt 80 19) (cachedGrid 80 19) base80_19 = true ∧
    basicTree 80 19 base80_19 = true := by
  have h : (initialOK (boxAt 80 19) (cachedGrid 80 19) base80_19 &&
      basicTree 80 19 base80_19) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_19 : Prepared 80 19 := Or.inr ⟨base80_19,init80_19⟩
def base80_20 : Nat := baseWord 80 20
theorem init80_20 : initialOK (boxAt 80 20) (cachedGrid 80 20) base80_20 = true ∧
    basicTree 80 20 base80_20 = true := by
  have h : (initialOK (boxAt 80 20) (cachedGrid 80 20) base80_20 &&
      basicTree 80 20 base80_20) = true := by
    rw [basicTree, treeAt_row 80 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep80_20 : Prepared 80 20 := Or.inr ⟨base80_20,init80_20⟩
theorem prep80_21 : Prepared 80 21 := Or.inl (by decide +kernel)
theorem prep80_22 : Prepared 80 22 := Or.inl (by decide +kernel)
theorem prep80_23 : Prepared 80 23 := Or.inl (by decide +kernel)
theorem prep80_24 : Prepared 80 24 := Or.inl (by decide +kernel)
theorem prep80_25 : Prepared 80 25 := Or.inl (by decide +kernel)
theorem prep80_26 : Prepared 80 26 := Or.inl (by decide +kernel)
theorem prep80_27 : Prepared 80 27 := Or.inl (by decide +kernel)
theorem prep80_28 : Prepared 80 28 := Or.inl (by decide +kernel)
theorem prep80_29 : Prepared 80 29 := Or.inl (by decide +kernel)
theorem prep80_30 : Prepared 80 30 := Or.inl (by decide +kernel)
theorem prep80_31 : Prepared 80 31 := Or.inl (by decide +kernel)

end Stage8Universal.D512
