import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base16_96 : Nat := baseWord 16 96
theorem init16_96 : initialOK (boxAt 16 96) (cachedGrid 16 96) base16_96 = true ∧
    basicTree 16 96 base16_96 = true := by
  have h : (initialOK (boxAt 16 96) (cachedGrid 16 96) base16_96 &&
      basicTree 16 96 base16_96) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_96 : Prepared 16 96 := Or.inr ⟨base16_96,init16_96⟩
theorem prep16_97 : Prepared 16 97 := Or.inl (by decide +kernel)
theorem prep16_98 : Prepared 16 98 := Or.inl (by decide +kernel)
theorem prep16_99 : Prepared 16 99 := Or.inl (by decide +kernel)
theorem prep16_100 : Prepared 16 100 := Or.inl (by decide +kernel)
theorem prep16_101 : Prepared 16 101 := Or.inl (by decide +kernel)
theorem prep16_102 : Prepared 16 102 := Or.inl (by decide +kernel)
theorem prep16_103 : Prepared 16 103 := Or.inl (by decide +kernel)
theorem prep16_104 : Prepared 16 104 := Or.inl (by decide +kernel)
theorem prep16_105 : Prepared 16 105 := Or.inl (by decide +kernel)
theorem prep16_106 : Prepared 16 106 := Or.inl (by decide +kernel)
theorem prep16_107 : Prepared 16 107 := Or.inl (by decide +kernel)
theorem prep16_108 : Prepared 16 108 := Or.inl (by decide +kernel)
theorem prep16_109 : Prepared 16 109 := Or.inl (by decide +kernel)
theorem prep16_110 : Prepared 16 110 := Or.inl (by decide +kernel)
theorem prep16_111 : Prepared 16 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
