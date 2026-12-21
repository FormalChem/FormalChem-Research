import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_96 : Nat := baseWord 17 96
theorem init17_96 : initialOK (boxAt 17 96) (cachedGrid 17 96) base17_96 = true ∧
    basicTree 17 96 base17_96 = true := by
  have h : (initialOK (boxAt 17 96) (cachedGrid 17 96) base17_96 &&
      basicTree 17 96 base17_96) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_96 : Prepared 17 96 := Or.inr ⟨base17_96,init17_96⟩
theorem prep17_97 : Prepared 17 97 := Or.inl (by decide +kernel)
theorem prep17_98 : Prepared 17 98 := Or.inl (by decide +kernel)
theorem prep17_99 : Prepared 17 99 := Or.inl (by decide +kernel)
theorem prep17_100 : Prepared 17 100 := Or.inl (by decide +kernel)
theorem prep17_101 : Prepared 17 101 := Or.inl (by decide +kernel)
theorem prep17_102 : Prepared 17 102 := Or.inl (by decide +kernel)
theorem prep17_103 : Prepared 17 103 := Or.inl (by decide +kernel)
theorem prep17_104 : Prepared 17 104 := Or.inl (by decide +kernel)
theorem prep17_105 : Prepared 17 105 := Or.inl (by decide +kernel)
theorem prep17_106 : Prepared 17 106 := Or.inl (by decide +kernel)
theorem prep17_107 : Prepared 17 107 := Or.inl (by decide +kernel)
theorem prep17_108 : Prepared 17 108 := Or.inl (by decide +kernel)
theorem prep17_109 : Prepared 17 109 := Or.inl (by decide +kernel)
theorem prep17_110 : Prepared 17 110 := Or.inl (by decide +kernel)
theorem prep17_111 : Prepared 17 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
