import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_96 : Nat := baseWord 10 96
theorem init10_96 : initialOK (boxAt 10 96) (cachedGrid 10 96) base10_96 = true ∧
    basicTree 10 96 base10_96 = true := by
  have h : (initialOK (boxAt 10 96) (cachedGrid 10 96) base10_96 &&
      basicTree 10 96 base10_96) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_96 : Prepared 10 96 := Or.inr ⟨base10_96,init10_96⟩
theorem prep10_97 : Prepared 10 97 := Or.inl (by decide +kernel)
theorem prep10_98 : Prepared 10 98 := Or.inl (by decide +kernel)
theorem prep10_99 : Prepared 10 99 := Or.inl (by decide +kernel)
theorem prep10_100 : Prepared 10 100 := Or.inl (by decide +kernel)
theorem prep10_101 : Prepared 10 101 := Or.inl (by decide +kernel)
theorem prep10_102 : Prepared 10 102 := Or.inl (by decide +kernel)
theorem prep10_103 : Prepared 10 103 := Or.inl (by decide +kernel)
theorem prep10_104 : Prepared 10 104 := Or.inl (by decide +kernel)
theorem prep10_105 : Prepared 10 105 := Or.inl (by decide +kernel)
theorem prep10_106 : Prepared 10 106 := Or.inl (by decide +kernel)
theorem prep10_107 : Prepared 10 107 := Or.inl (by decide +kernel)
theorem prep10_108 : Prepared 10 108 := Or.inl (by decide +kernel)
theorem prep10_109 : Prepared 10 109 := Or.inl (by decide +kernel)
theorem prep10_110 : Prepared 10 110 := Or.inl (by decide +kernel)
theorem prep10_111 : Prepared 10 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
