import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base13_96 : Nat := baseWord 13 96
theorem init13_96 : initialOK (boxAt 13 96) (cachedGrid 13 96) base13_96 = true ∧
    basicTree 13 96 base13_96 = true := by
  have h : (initialOK (boxAt 13 96) (cachedGrid 13 96) base13_96 &&
      basicTree 13 96 base13_96) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_96 : Prepared 13 96 := Or.inr ⟨base13_96,init13_96⟩
theorem prep13_97 : Prepared 13 97 := Or.inl (by decide +kernel)
theorem prep13_98 : Prepared 13 98 := Or.inl (by decide +kernel)
theorem prep13_99 : Prepared 13 99 := Or.inl (by decide +kernel)
theorem prep13_100 : Prepared 13 100 := Or.inl (by decide +kernel)
theorem prep13_101 : Prepared 13 101 := Or.inl (by decide +kernel)
theorem prep13_102 : Prepared 13 102 := Or.inl (by decide +kernel)
theorem prep13_103 : Prepared 13 103 := Or.inl (by decide +kernel)
theorem prep13_104 : Prepared 13 104 := Or.inl (by decide +kernel)
theorem prep13_105 : Prepared 13 105 := Or.inl (by decide +kernel)
theorem prep13_106 : Prepared 13 106 := Or.inl (by decide +kernel)
theorem prep13_107 : Prepared 13 107 := Or.inl (by decide +kernel)
theorem prep13_108 : Prepared 13 108 := Or.inl (by decide +kernel)
theorem prep13_109 : Prepared 13 109 := Or.inl (by decide +kernel)
theorem prep13_110 : Prepared 13 110 := Or.inl (by decide +kernel)
theorem prep13_111 : Prepared 13 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
