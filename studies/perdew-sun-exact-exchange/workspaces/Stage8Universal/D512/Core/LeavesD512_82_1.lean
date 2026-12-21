import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base82_16 : Nat := baseWord 82 16
theorem init82_16 : initialOK (boxAt 82 16) (cachedGrid 82 16) base82_16 = true ∧
    basicTree 82 16 base82_16 = true := by
  have h : (initialOK (boxAt 82 16) (cachedGrid 82 16) base82_16 &&
      basicTree 82 16 base82_16) = true := by
    rw [basicTree, treeAt_row 82 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep82_16 : Prepared 82 16 := Or.inr ⟨base82_16,init82_16⟩
theorem prep82_17 : Prepared 82 17 := Or.inl (by decide +kernel)
theorem prep82_18 : Prepared 82 18 := Or.inl (by decide +kernel)
theorem prep82_19 : Prepared 82 19 := Or.inl (by decide +kernel)
theorem prep82_20 : Prepared 82 20 := Or.inl (by decide +kernel)
theorem prep82_21 : Prepared 82 21 := Or.inl (by decide +kernel)
theorem prep82_22 : Prepared 82 22 := Or.inl (by decide +kernel)
theorem prep82_23 : Prepared 82 23 := Or.inl (by decide +kernel)
theorem prep82_24 : Prepared 82 24 := Or.inl (by decide +kernel)
theorem prep82_25 : Prepared 82 25 := Or.inl (by decide +kernel)
theorem prep82_26 : Prepared 82 26 := Or.inl (by decide +kernel)
theorem prep82_27 : Prepared 82 27 := Or.inl (by decide +kernel)
theorem prep82_28 : Prepared 82 28 := Or.inl (by decide +kernel)
theorem prep82_29 : Prepared 82 29 := Or.inl (by decide +kernel)
theorem prep82_30 : Prepared 82 30 := Or.inl (by decide +kernel)
theorem prep82_31 : Prepared 82 31 := Or.inl (by decide +kernel)

end Stage8Universal.D512
