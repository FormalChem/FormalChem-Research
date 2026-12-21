import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base44_96 : Nat := baseWord 44 96
theorem init44_96 : initialOK (boxAt 44 96) (cachedGrid 44 96) base44_96 = true ∧
    basicTree 44 96 base44_96 = true := by
  have h : (initialOK (boxAt 44 96) (cachedGrid 44 96) base44_96 &&
      basicTree 44 96 base44_96) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_96 : Prepared 44 96 := Or.inr ⟨base44_96,init44_96⟩
theorem prep44_97 : Prepared 44 97 := Or.inl (by decide +kernel)
theorem prep44_98 : Prepared 44 98 := Or.inl (by decide +kernel)
theorem prep44_99 : Prepared 44 99 := Or.inl (by decide +kernel)
theorem prep44_100 : Prepared 44 100 := Or.inl (by decide +kernel)
theorem prep44_101 : Prepared 44 101 := Or.inl (by decide +kernel)
theorem prep44_102 : Prepared 44 102 := Or.inl (by decide +kernel)
theorem prep44_103 : Prepared 44 103 := Or.inl (by decide +kernel)
theorem prep44_104 : Prepared 44 104 := Or.inl (by decide +kernel)
theorem prep44_105 : Prepared 44 105 := Or.inl (by decide +kernel)
theorem prep44_106 : Prepared 44 106 := Or.inl (by decide +kernel)
theorem prep44_107 : Prepared 44 107 := Or.inl (by decide +kernel)
theorem prep44_108 : Prepared 44 108 := Or.inl (by decide +kernel)
theorem prep44_109 : Prepared 44 109 := Or.inl (by decide +kernel)
theorem prep44_110 : Prepared 44 110 := Or.inl (by decide +kernel)
theorem prep44_111 : Prepared 44 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
