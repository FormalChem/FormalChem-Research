import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base31_96 : Nat := baseWord 31 96
theorem init31_96 : initialOK (boxAt 31 96) (cachedGrid 31 96) base31_96 = true ∧
    basicTree 31 96 base31_96 = true := by
  have h : (initialOK (boxAt 31 96) (cachedGrid 31 96) base31_96 &&
      basicTree 31 96 base31_96) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_96 : Prepared 31 96 := Or.inr ⟨base31_96,init31_96⟩
theorem prep31_97 : Prepared 31 97 := Or.inl (by decide +kernel)
theorem prep31_98 : Prepared 31 98 := Or.inl (by decide +kernel)
theorem prep31_99 : Prepared 31 99 := Or.inl (by decide +kernel)
theorem prep31_100 : Prepared 31 100 := Or.inl (by decide +kernel)
theorem prep31_101 : Prepared 31 101 := Or.inl (by decide +kernel)
theorem prep31_102 : Prepared 31 102 := Or.inl (by decide +kernel)
theorem prep31_103 : Prepared 31 103 := Or.inl (by decide +kernel)
theorem prep31_104 : Prepared 31 104 := Or.inl (by decide +kernel)
theorem prep31_105 : Prepared 31 105 := Or.inl (by decide +kernel)
theorem prep31_106 : Prepared 31 106 := Or.inl (by decide +kernel)
theorem prep31_107 : Prepared 31 107 := Or.inl (by decide +kernel)
theorem prep31_108 : Prepared 31 108 := Or.inl (by decide +kernel)
theorem prep31_109 : Prepared 31 109 := Or.inl (by decide +kernel)
theorem prep31_110 : Prepared 31 110 := Or.inl (by decide +kernel)
theorem prep31_111 : Prepared 31 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
