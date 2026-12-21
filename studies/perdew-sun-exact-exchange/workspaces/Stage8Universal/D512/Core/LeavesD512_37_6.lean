import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base37_96 : Nat := baseWord 37 96
theorem init37_96 : initialOK (boxAt 37 96) (cachedGrid 37 96) base37_96 = true ∧
    basicTree 37 96 base37_96 = true := by
  have h : (initialOK (boxAt 37 96) (cachedGrid 37 96) base37_96 &&
      basicTree 37 96 base37_96) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_96 : Prepared 37 96 := Or.inr ⟨base37_96,init37_96⟩
theorem prep37_97 : Prepared 37 97 := Or.inl (by decide +kernel)
theorem prep37_98 : Prepared 37 98 := Or.inl (by decide +kernel)
theorem prep37_99 : Prepared 37 99 := Or.inl (by decide +kernel)
theorem prep37_100 : Prepared 37 100 := Or.inl (by decide +kernel)
theorem prep37_101 : Prepared 37 101 := Or.inl (by decide +kernel)
theorem prep37_102 : Prepared 37 102 := Or.inl (by decide +kernel)
theorem prep37_103 : Prepared 37 103 := Or.inl (by decide +kernel)
theorem prep37_104 : Prepared 37 104 := Or.inl (by decide +kernel)
theorem prep37_105 : Prepared 37 105 := Or.inl (by decide +kernel)
theorem prep37_106 : Prepared 37 106 := Or.inl (by decide +kernel)
theorem prep37_107 : Prepared 37 107 := Or.inl (by decide +kernel)
theorem prep37_108 : Prepared 37 108 := Or.inl (by decide +kernel)
theorem prep37_109 : Prepared 37 109 := Or.inl (by decide +kernel)
theorem prep37_110 : Prepared 37 110 := Or.inl (by decide +kernel)
theorem prep37_111 : Prepared 37 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
