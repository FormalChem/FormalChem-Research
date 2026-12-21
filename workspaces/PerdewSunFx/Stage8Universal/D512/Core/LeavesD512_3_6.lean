import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_96 : Nat := baseWord 3 96
theorem init3_96 : initialOK (boxAt 3 96) (cachedGrid 3 96) base3_96 = true ∧
    basicTree 3 96 base3_96 = true := by
  have h : (initialOK (boxAt 3 96) (cachedGrid 3 96) base3_96 &&
      basicTree 3 96 base3_96) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_96 : Prepared 3 96 := Or.inr ⟨base3_96,init3_96⟩
theorem prep3_97 : Prepared 3 97 := Or.inl (by decide +kernel)
theorem prep3_98 : Prepared 3 98 := Or.inl (by decide +kernel)
theorem prep3_99 : Prepared 3 99 := Or.inl (by decide +kernel)
theorem prep3_100 : Prepared 3 100 := Or.inl (by decide +kernel)
theorem prep3_101 : Prepared 3 101 := Or.inl (by decide +kernel)
theorem prep3_102 : Prepared 3 102 := Or.inl (by decide +kernel)
theorem prep3_103 : Prepared 3 103 := Or.inl (by decide +kernel)
theorem prep3_104 : Prepared 3 104 := Or.inl (by decide +kernel)
theorem prep3_105 : Prepared 3 105 := Or.inl (by decide +kernel)
theorem prep3_106 : Prepared 3 106 := Or.inl (by decide +kernel)
theorem prep3_107 : Prepared 3 107 := Or.inl (by decide +kernel)
theorem prep3_108 : Prepared 3 108 := Or.inl (by decide +kernel)
theorem prep3_109 : Prepared 3 109 := Or.inl (by decide +kernel)
theorem prep3_110 : Prepared 3 110 := Or.inl (by decide +kernel)
theorem prep3_111 : Prepared 3 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
