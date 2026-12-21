import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base92_0 : Nat := baseWord 92 0
theorem init92_0 : initialOK (boxAt 92 0) (cachedGrid 92 0) base92_0 = true ∧
    basicTree 92 0 base92_0 = true := by
  have h : (initialOK (boxAt 92 0) (cachedGrid 92 0) base92_0 &&
      basicTree 92 0 base92_0) = true := by
    rw [basicTree, treeAt_row 92 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep92_0 : Prepared 92 0 := Or.inr ⟨base92_0,init92_0⟩
theorem prep92_1 : Prepared 92 1 := Or.inl (by decide +kernel)
theorem prep92_2 : Prepared 92 2 := Or.inl (by decide +kernel)
theorem prep92_3 : Prepared 92 3 := Or.inl (by decide +kernel)
theorem prep92_4 : Prepared 92 4 := Or.inl (by decide +kernel)
theorem prep92_5 : Prepared 92 5 := Or.inl (by decide +kernel)
theorem prep92_6 : Prepared 92 6 := Or.inl (by decide +kernel)
theorem prep92_7 : Prepared 92 7 := Or.inl (by decide +kernel)
theorem prep92_8 : Prepared 92 8 := Or.inl (by decide +kernel)
theorem prep92_9 : Prepared 92 9 := Or.inl (by decide +kernel)
theorem prep92_10 : Prepared 92 10 := Or.inl (by decide +kernel)
theorem prep92_11 : Prepared 92 11 := Or.inl (by decide +kernel)
theorem prep92_12 : Prepared 92 12 := Or.inl (by decide +kernel)
theorem prep92_13 : Prepared 92 13 := Or.inl (by decide +kernel)
theorem prep92_14 : Prepared 92 14 := Or.inl (by decide +kernel)
theorem prep92_15 : Prepared 92 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
