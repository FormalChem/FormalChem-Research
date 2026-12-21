import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base39_96 : Nat := baseWord 39 96
theorem init39_96 : initialOK (boxAt 39 96) (cachedGrid 39 96) base39_96 = true ∧
    basicTree 39 96 base39_96 = true := by
  have h : (initialOK (boxAt 39 96) (cachedGrid 39 96) base39_96 &&
      basicTree 39 96 base39_96) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_96 : Prepared 39 96 := Or.inr ⟨base39_96,init39_96⟩
theorem prep39_97 : Prepared 39 97 := Or.inl (by decide +kernel)
theorem prep39_98 : Prepared 39 98 := Or.inl (by decide +kernel)
theorem prep39_99 : Prepared 39 99 := Or.inl (by decide +kernel)
theorem prep39_100 : Prepared 39 100 := Or.inl (by decide +kernel)
theorem prep39_101 : Prepared 39 101 := Or.inl (by decide +kernel)
theorem prep39_102 : Prepared 39 102 := Or.inl (by decide +kernel)
theorem prep39_103 : Prepared 39 103 := Or.inl (by decide +kernel)
theorem prep39_104 : Prepared 39 104 := Or.inl (by decide +kernel)
theorem prep39_105 : Prepared 39 105 := Or.inl (by decide +kernel)
theorem prep39_106 : Prepared 39 106 := Or.inl (by decide +kernel)
theorem prep39_107 : Prepared 39 107 := Or.inl (by decide +kernel)
theorem prep39_108 : Prepared 39 108 := Or.inl (by decide +kernel)
theorem prep39_109 : Prepared 39 109 := Or.inl (by decide +kernel)
theorem prep39_110 : Prepared 39 110 := Or.inl (by decide +kernel)
theorem prep39_111 : Prepared 39 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
