import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base2_96 : Nat := baseWord 2 96
theorem init2_96 : initialOK (boxAt 2 96) (cachedGrid 2 96) base2_96 = true ∧
    basicTree 2 96 base2_96 = true := by
  have h : (initialOK (boxAt 2 96) (cachedGrid 2 96) base2_96 &&
      basicTree 2 96 base2_96) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_96 : Prepared 2 96 := Or.inr ⟨base2_96,init2_96⟩
theorem prep2_97 : Prepared 2 97 := Or.inl (by decide +kernel)
theorem prep2_98 : Prepared 2 98 := Or.inl (by decide +kernel)
theorem prep2_99 : Prepared 2 99 := Or.inl (by decide +kernel)
theorem prep2_100 : Prepared 2 100 := Or.inl (by decide +kernel)
theorem prep2_101 : Prepared 2 101 := Or.inl (by decide +kernel)
theorem prep2_102 : Prepared 2 102 := Or.inl (by decide +kernel)
theorem prep2_103 : Prepared 2 103 := Or.inl (by decide +kernel)
theorem prep2_104 : Prepared 2 104 := Or.inl (by decide +kernel)
theorem prep2_105 : Prepared 2 105 := Or.inl (by decide +kernel)
theorem prep2_106 : Prepared 2 106 := Or.inl (by decide +kernel)
theorem prep2_107 : Prepared 2 107 := Or.inl (by decide +kernel)
theorem prep2_108 : Prepared 2 108 := Or.inl (by decide +kernel)
theorem prep2_109 : Prepared 2 109 := Or.inl (by decide +kernel)
theorem prep2_110 : Prepared 2 110 := Or.inl (by decide +kernel)
theorem prep2_111 : Prepared 2 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
