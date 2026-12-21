import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base18_96 : Nat := baseWord 18 96
theorem init18_96 : initialOK (boxAt 18 96) (cachedGrid 18 96) base18_96 = true ∧
    basicTree 18 96 base18_96 = true := by
  have h : (initialOK (boxAt 18 96) (cachedGrid 18 96) base18_96 &&
      basicTree 18 96 base18_96) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_96 : Prepared 18 96 := Or.inr ⟨base18_96,init18_96⟩
theorem prep18_97 : Prepared 18 97 := Or.inl (by decide +kernel)
theorem prep18_98 : Prepared 18 98 := Or.inl (by decide +kernel)
theorem prep18_99 : Prepared 18 99 := Or.inl (by decide +kernel)
theorem prep18_100 : Prepared 18 100 := Or.inl (by decide +kernel)
theorem prep18_101 : Prepared 18 101 := Or.inl (by decide +kernel)
theorem prep18_102 : Prepared 18 102 := Or.inl (by decide +kernel)
theorem prep18_103 : Prepared 18 103 := Or.inl (by decide +kernel)
theorem prep18_104 : Prepared 18 104 := Or.inl (by decide +kernel)
theorem prep18_105 : Prepared 18 105 := Or.inl (by decide +kernel)
theorem prep18_106 : Prepared 18 106 := Or.inl (by decide +kernel)
theorem prep18_107 : Prepared 18 107 := Or.inl (by decide +kernel)
theorem prep18_108 : Prepared 18 108 := Or.inl (by decide +kernel)
theorem prep18_109 : Prepared 18 109 := Or.inl (by decide +kernel)
theorem prep18_110 : Prepared 18 110 := Or.inl (by decide +kernel)
theorem prep18_111 : Prepared 18 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
