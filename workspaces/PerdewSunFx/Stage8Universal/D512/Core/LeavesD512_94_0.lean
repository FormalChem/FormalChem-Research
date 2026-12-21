import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base94_0 : Nat := baseWord 94 0
theorem init94_0 : initialOK (boxAt 94 0) (cachedGrid 94 0) base94_0 = true ∧
    basicTree 94 0 base94_0 = true := by
  have h : (initialOK (boxAt 94 0) (cachedGrid 94 0) base94_0 &&
      basicTree 94 0 base94_0) = true := by
    rw [basicTree, treeAt_row 94 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep94_0 : Prepared 94 0 := Or.inr ⟨base94_0,init94_0⟩
theorem prep94_1 : Prepared 94 1 := Or.inl (by decide +kernel)
theorem prep94_2 : Prepared 94 2 := Or.inl (by decide +kernel)
theorem prep94_3 : Prepared 94 3 := Or.inl (by decide +kernel)
theorem prep94_4 : Prepared 94 4 := Or.inl (by decide +kernel)
theorem prep94_5 : Prepared 94 5 := Or.inl (by decide +kernel)
theorem prep94_6 : Prepared 94 6 := Or.inl (by decide +kernel)
theorem prep94_7 : Prepared 94 7 := Or.inl (by decide +kernel)
theorem prep94_8 : Prepared 94 8 := Or.inl (by decide +kernel)
theorem prep94_9 : Prepared 94 9 := Or.inl (by decide +kernel)
theorem prep94_10 : Prepared 94 10 := Or.inl (by decide +kernel)
theorem prep94_11 : Prepared 94 11 := Or.inl (by decide +kernel)
theorem prep94_12 : Prepared 94 12 := Or.inl (by decide +kernel)
theorem prep94_13 : Prepared 94 13 := Or.inl (by decide +kernel)
theorem prep94_14 : Prepared 94 14 := Or.inl (by decide +kernel)
theorem prep94_15 : Prepared 94 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
