import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base19_96 : Nat := baseWord 19 96
theorem init19_96 : initialOK (boxAt 19 96) (cachedGrid 19 96) base19_96 = true ∧
    basicTree 19 96 base19_96 = true := by
  have h : (initialOK (boxAt 19 96) (cachedGrid 19 96) base19_96 &&
      basicTree 19 96 base19_96) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_96 : Prepared 19 96 := Or.inr ⟨base19_96,init19_96⟩
theorem prep19_97 : Prepared 19 97 := Or.inl (by decide +kernel)
theorem prep19_98 : Prepared 19 98 := Or.inl (by decide +kernel)
theorem prep19_99 : Prepared 19 99 := Or.inl (by decide +kernel)
theorem prep19_100 : Prepared 19 100 := Or.inl (by decide +kernel)
theorem prep19_101 : Prepared 19 101 := Or.inl (by decide +kernel)
theorem prep19_102 : Prepared 19 102 := Or.inl (by decide +kernel)
theorem prep19_103 : Prepared 19 103 := Or.inl (by decide +kernel)
theorem prep19_104 : Prepared 19 104 := Or.inl (by decide +kernel)
theorem prep19_105 : Prepared 19 105 := Or.inl (by decide +kernel)
theorem prep19_106 : Prepared 19 106 := Or.inl (by decide +kernel)
theorem prep19_107 : Prepared 19 107 := Or.inl (by decide +kernel)
theorem prep19_108 : Prepared 19 108 := Or.inl (by decide +kernel)
theorem prep19_109 : Prepared 19 109 := Or.inl (by decide +kernel)
theorem prep19_110 : Prepared 19 110 := Or.inl (by decide +kernel)
theorem prep19_111 : Prepared 19 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
