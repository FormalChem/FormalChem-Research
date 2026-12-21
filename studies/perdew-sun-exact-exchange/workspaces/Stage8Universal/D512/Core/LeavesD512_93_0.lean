import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base93_0 : Nat := baseWord 93 0
theorem init93_0 : initialOK (boxAt 93 0) (cachedGrid 93 0) base93_0 = true ∧
    basicTree 93 0 base93_0 = true := by
  have h : (initialOK (boxAt 93 0) (cachedGrid 93 0) base93_0 &&
      basicTree 93 0 base93_0) = true := by
    rw [basicTree, treeAt_row 93 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep93_0 : Prepared 93 0 := Or.inr ⟨base93_0,init93_0⟩
theorem prep93_1 : Prepared 93 1 := Or.inl (by decide +kernel)
theorem prep93_2 : Prepared 93 2 := Or.inl (by decide +kernel)
theorem prep93_3 : Prepared 93 3 := Or.inl (by decide +kernel)
theorem prep93_4 : Prepared 93 4 := Or.inl (by decide +kernel)
theorem prep93_5 : Prepared 93 5 := Or.inl (by decide +kernel)
theorem prep93_6 : Prepared 93 6 := Or.inl (by decide +kernel)
theorem prep93_7 : Prepared 93 7 := Or.inl (by decide +kernel)
theorem prep93_8 : Prepared 93 8 := Or.inl (by decide +kernel)
theorem prep93_9 : Prepared 93 9 := Or.inl (by decide +kernel)
theorem prep93_10 : Prepared 93 10 := Or.inl (by decide +kernel)
theorem prep93_11 : Prepared 93 11 := Or.inl (by decide +kernel)
theorem prep93_12 : Prepared 93 12 := Or.inl (by decide +kernel)
theorem prep93_13 : Prepared 93 13 := Or.inl (by decide +kernel)
theorem prep93_14 : Prepared 93 14 := Or.inl (by decide +kernel)
theorem prep93_15 : Prepared 93 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
