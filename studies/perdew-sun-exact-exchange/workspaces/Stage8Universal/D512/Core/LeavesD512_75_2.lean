import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base75_32 : Nat := baseWord 75 32
theorem init75_32 : initialOK (boxAt 75 32) (cachedGrid 75 32) base75_32 = true ∧
    basicTree 75 32 base75_32 = true := by
  have h : (initialOK (boxAt 75 32) (cachedGrid 75 32) base75_32 &&
      basicTree 75 32 base75_32) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_32 : Prepared 75 32 := Or.inr ⟨base75_32,init75_32⟩
def base75_33 : Nat := baseWord 75 33
theorem init75_33 : initialOK (boxAt 75 33) (cachedGrid 75 33) base75_33 = true ∧
    basicTree 75 33 base75_33 = true := by
  have h : (initialOK (boxAt 75 33) (cachedGrid 75 33) base75_33 &&
      basicTree 75 33 base75_33) = true := by
    rw [basicTree, treeAt_row 75 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep75_33 : Prepared 75 33 := Or.inr ⟨base75_33,init75_33⟩
theorem prep75_34 : Prepared 75 34 := Or.inl (by decide +kernel)
theorem prep75_35 : Prepared 75 35 := Or.inl (by decide +kernel)
theorem prep75_36 : Prepared 75 36 := Or.inl (by decide +kernel)
theorem prep75_37 : Prepared 75 37 := Or.inl (by decide +kernel)
theorem prep75_38 : Prepared 75 38 := Or.inl (by decide +kernel)
theorem prep75_39 : Prepared 75 39 := Or.inl (by decide +kernel)
theorem prep75_40 : Prepared 75 40 := Or.inl (by decide +kernel)
theorem prep75_41 : Prepared 75 41 := Or.inl (by decide +kernel)
theorem prep75_42 : Prepared 75 42 := Or.inl (by decide +kernel)
theorem prep75_43 : Prepared 75 43 := Or.inl (by decide +kernel)
theorem prep75_44 : Prepared 75 44 := Or.inl (by decide +kernel)
theorem prep75_45 : Prepared 75 45 := Or.inl (by decide +kernel)
theorem prep75_46 : Prepared 75 46 := Or.inl (by decide +kernel)
theorem prep75_47 : Prepared 75 47 := Or.inl (by decide +kernel)

end Stage8Universal.D512
