import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base81_16 : Nat := baseWord 81 16
theorem init81_16 : initialOK (boxAt 81 16) (cachedGrid 81 16) base81_16 = true ∧
    basicTree 81 16 base81_16 = true := by
  have h : (initialOK (boxAt 81 16) (cachedGrid 81 16) base81_16 &&
      basicTree 81 16 base81_16) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_16 : Prepared 81 16 := Or.inr ⟨base81_16,init81_16⟩
def base81_17 : Nat := baseWord 81 17
theorem init81_17 : initialOK (boxAt 81 17) (cachedGrid 81 17) base81_17 = true ∧
    basicTree 81 17 base81_17 = true := by
  have h : (initialOK (boxAt 81 17) (cachedGrid 81 17) base81_17 &&
      basicTree 81 17 base81_17) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_17 : Prepared 81 17 := Or.inr ⟨base81_17,init81_17⟩
def base81_18 : Nat := baseWord 81 18
theorem init81_18 : initialOK (boxAt 81 18) (cachedGrid 81 18) base81_18 = true ∧
    basicTree 81 18 base81_18 = true := by
  have h : (initialOK (boxAt 81 18) (cachedGrid 81 18) base81_18 &&
      basicTree 81 18 base81_18) = true := by
    rw [basicTree, treeAt_row 81 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep81_18 : Prepared 81 18 := Or.inr ⟨base81_18,init81_18⟩
theorem prep81_19 : Prepared 81 19 := Or.inl (by decide +kernel)
theorem prep81_20 : Prepared 81 20 := Or.inl (by decide +kernel)
theorem prep81_21 : Prepared 81 21 := Or.inl (by decide +kernel)
theorem prep81_22 : Prepared 81 22 := Or.inl (by decide +kernel)
theorem prep81_23 : Prepared 81 23 := Or.inl (by decide +kernel)
theorem prep81_24 : Prepared 81 24 := Or.inl (by decide +kernel)
theorem prep81_25 : Prepared 81 25 := Or.inl (by decide +kernel)
theorem prep81_26 : Prepared 81 26 := Or.inl (by decide +kernel)
theorem prep81_27 : Prepared 81 27 := Or.inl (by decide +kernel)
theorem prep81_28 : Prepared 81 28 := Or.inl (by decide +kernel)
theorem prep81_29 : Prepared 81 29 := Or.inl (by decide +kernel)
theorem prep81_30 : Prepared 81 30 := Or.inl (by decide +kernel)
theorem prep81_31 : Prepared 81 31 := Or.inl (by decide +kernel)

end Stage8Universal.D512
