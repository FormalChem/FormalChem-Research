import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_96 : Nat := baseWord 11 96
theorem init11_96 : initialOK (boxAt 11 96) (cachedGrid 11 96) base11_96 = true ∧
    basicTree 11 96 base11_96 = true := by
  have h : (initialOK (boxAt 11 96) (cachedGrid 11 96) base11_96 &&
      basicTree 11 96 base11_96) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_96 : Prepared 11 96 := Or.inr ⟨base11_96,init11_96⟩
theorem prep11_97 : Prepared 11 97 := Or.inl (by decide +kernel)
theorem prep11_98 : Prepared 11 98 := Or.inl (by decide +kernel)
theorem prep11_99 : Prepared 11 99 := Or.inl (by decide +kernel)
theorem prep11_100 : Prepared 11 100 := Or.inl (by decide +kernel)
theorem prep11_101 : Prepared 11 101 := Or.inl (by decide +kernel)
theorem prep11_102 : Prepared 11 102 := Or.inl (by decide +kernel)
theorem prep11_103 : Prepared 11 103 := Or.inl (by decide +kernel)
theorem prep11_104 : Prepared 11 104 := Or.inl (by decide +kernel)
theorem prep11_105 : Prepared 11 105 := Or.inl (by decide +kernel)
theorem prep11_106 : Prepared 11 106 := Or.inl (by decide +kernel)
theorem prep11_107 : Prepared 11 107 := Or.inl (by decide +kernel)
theorem prep11_108 : Prepared 11 108 := Or.inl (by decide +kernel)
theorem prep11_109 : Prepared 11 109 := Or.inl (by decide +kernel)
theorem prep11_110 : Prepared 11 110 := Or.inl (by decide +kernel)
theorem prep11_111 : Prepared 11 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
