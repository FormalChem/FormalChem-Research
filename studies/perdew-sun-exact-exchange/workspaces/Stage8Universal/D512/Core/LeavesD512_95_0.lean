import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base95_0 : Nat := baseWord 95 0
theorem init95_0 : initialOK (boxAt 95 0) (cachedGrid 95 0) base95_0 = true ∧
    basicTree 95 0 base95_0 = true := by
  have h : (initialOK (boxAt 95 0) (cachedGrid 95 0) base95_0 &&
      basicTree 95 0 base95_0) = true := by
    rw [basicTree, treeAt_row 95 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep95_0 : Prepared 95 0 := Or.inr ⟨base95_0,init95_0⟩
theorem prep95_1 : Prepared 95 1 := Or.inl (by decide +kernel)
theorem prep95_2 : Prepared 95 2 := Or.inl (by decide +kernel)
theorem prep95_3 : Prepared 95 3 := Or.inl (by decide +kernel)
theorem prep95_4 : Prepared 95 4 := Or.inl (by decide +kernel)
theorem prep95_5 : Prepared 95 5 := Or.inl (by decide +kernel)
theorem prep95_6 : Prepared 95 6 := Or.inl (by decide +kernel)
theorem prep95_7 : Prepared 95 7 := Or.inl (by decide +kernel)
theorem prep95_8 : Prepared 95 8 := Or.inl (by decide +kernel)
theorem prep95_9 : Prepared 95 9 := Or.inl (by decide +kernel)
theorem prep95_10 : Prepared 95 10 := Or.inl (by decide +kernel)
theorem prep95_11 : Prepared 95 11 := Or.inl (by decide +kernel)
theorem prep95_12 : Prepared 95 12 := Or.inl (by decide +kernel)
theorem prep95_13 : Prepared 95 13 := Or.inl (by decide +kernel)
theorem prep95_14 : Prepared 95 14 := Or.inl (by decide +kernel)
theorem prep95_15 : Prepared 95 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
