import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_96 : Nat := baseWord 8 96
theorem init8_96 : initialOK (boxAt 8 96) (cachedGrid 8 96) base8_96 = true ∧
    basicTree 8 96 base8_96 = true := by
  have h : (initialOK (boxAt 8 96) (cachedGrid 8 96) base8_96 &&
      basicTree 8 96 base8_96) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_96 : Prepared 8 96 := Or.inr ⟨base8_96,init8_96⟩
theorem prep8_97 : Prepared 8 97 := Or.inl (by decide +kernel)
theorem prep8_98 : Prepared 8 98 := Or.inl (by decide +kernel)
theorem prep8_99 : Prepared 8 99 := Or.inl (by decide +kernel)
theorem prep8_100 : Prepared 8 100 := Or.inl (by decide +kernel)
theorem prep8_101 : Prepared 8 101 := Or.inl (by decide +kernel)
theorem prep8_102 : Prepared 8 102 := Or.inl (by decide +kernel)
theorem prep8_103 : Prepared 8 103 := Or.inl (by decide +kernel)
theorem prep8_104 : Prepared 8 104 := Or.inl (by decide +kernel)
theorem prep8_105 : Prepared 8 105 := Or.inl (by decide +kernel)
theorem prep8_106 : Prepared 8 106 := Or.inl (by decide +kernel)
theorem prep8_107 : Prepared 8 107 := Or.inl (by decide +kernel)
theorem prep8_108 : Prepared 8 108 := Or.inl (by decide +kernel)
theorem prep8_109 : Prepared 8 109 := Or.inl (by decide +kernel)
theorem prep8_110 : Prepared 8 110 := Or.inl (by decide +kernel)
theorem prep8_111 : Prepared 8 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
