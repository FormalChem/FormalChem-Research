import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_96 : Nat := baseWord 4 96
theorem init4_96 : initialOK (boxAt 4 96) (cachedGrid 4 96) base4_96 = true ∧
    basicTree 4 96 base4_96 = true := by
  have h : (initialOK (boxAt 4 96) (cachedGrid 4 96) base4_96 &&
      basicTree 4 96 base4_96) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_96 : Prepared 4 96 := Or.inr ⟨base4_96,init4_96⟩
theorem prep4_97 : Prepared 4 97 := Or.inl (by decide +kernel)
theorem prep4_98 : Prepared 4 98 := Or.inl (by decide +kernel)
theorem prep4_99 : Prepared 4 99 := Or.inl (by decide +kernel)
theorem prep4_100 : Prepared 4 100 := Or.inl (by decide +kernel)
theorem prep4_101 : Prepared 4 101 := Or.inl (by decide +kernel)
theorem prep4_102 : Prepared 4 102 := Or.inl (by decide +kernel)
theorem prep4_103 : Prepared 4 103 := Or.inl (by decide +kernel)
theorem prep4_104 : Prepared 4 104 := Or.inl (by decide +kernel)
theorem prep4_105 : Prepared 4 105 := Or.inl (by decide +kernel)
theorem prep4_106 : Prepared 4 106 := Or.inl (by decide +kernel)
theorem prep4_107 : Prepared 4 107 := Or.inl (by decide +kernel)
theorem prep4_108 : Prepared 4 108 := Or.inl (by decide +kernel)
theorem prep4_109 : Prepared 4 109 := Or.inl (by decide +kernel)
theorem prep4_110 : Prepared 4 110 := Or.inl (by decide +kernel)
theorem prep4_111 : Prepared 4 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
