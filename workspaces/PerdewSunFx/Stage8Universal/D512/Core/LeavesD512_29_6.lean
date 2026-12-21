import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base29_96 : Nat := baseWord 29 96
theorem init29_96 : initialOK (boxAt 29 96) (cachedGrid 29 96) base29_96 = true ∧
    basicTree 29 96 base29_96 = true := by
  have h : (initialOK (boxAt 29 96) (cachedGrid 29 96) base29_96 &&
      basicTree 29 96 base29_96) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_96 : Prepared 29 96 := Or.inr ⟨base29_96,init29_96⟩
theorem prep29_97 : Prepared 29 97 := Or.inl (by decide +kernel)
theorem prep29_98 : Prepared 29 98 := Or.inl (by decide +kernel)
theorem prep29_99 : Prepared 29 99 := Or.inl (by decide +kernel)
theorem prep29_100 : Prepared 29 100 := Or.inl (by decide +kernel)
theorem prep29_101 : Prepared 29 101 := Or.inl (by decide +kernel)
theorem prep29_102 : Prepared 29 102 := Or.inl (by decide +kernel)
theorem prep29_103 : Prepared 29 103 := Or.inl (by decide +kernel)
theorem prep29_104 : Prepared 29 104 := Or.inl (by decide +kernel)
theorem prep29_105 : Prepared 29 105 := Or.inl (by decide +kernel)
theorem prep29_106 : Prepared 29 106 := Or.inl (by decide +kernel)
theorem prep29_107 : Prepared 29 107 := Or.inl (by decide +kernel)
theorem prep29_108 : Prepared 29 108 := Or.inl (by decide +kernel)
theorem prep29_109 : Prepared 29 109 := Or.inl (by decide +kernel)
theorem prep29_110 : Prepared 29 110 := Or.inl (by decide +kernel)
theorem prep29_111 : Prepared 29 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
