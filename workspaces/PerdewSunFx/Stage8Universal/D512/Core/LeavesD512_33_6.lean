import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base33_96 : Nat := baseWord 33 96
theorem init33_96 : initialOK (boxAt 33 96) (cachedGrid 33 96) base33_96 = true ∧
    basicTree 33 96 base33_96 = true := by
  have h : (initialOK (boxAt 33 96) (cachedGrid 33 96) base33_96 &&
      basicTree 33 96 base33_96) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_96 : Prepared 33 96 := Or.inr ⟨base33_96,init33_96⟩
theorem prep33_97 : Prepared 33 97 := Or.inl (by decide +kernel)
theorem prep33_98 : Prepared 33 98 := Or.inl (by decide +kernel)
theorem prep33_99 : Prepared 33 99 := Or.inl (by decide +kernel)
theorem prep33_100 : Prepared 33 100 := Or.inl (by decide +kernel)
theorem prep33_101 : Prepared 33 101 := Or.inl (by decide +kernel)
theorem prep33_102 : Prepared 33 102 := Or.inl (by decide +kernel)
theorem prep33_103 : Prepared 33 103 := Or.inl (by decide +kernel)
theorem prep33_104 : Prepared 33 104 := Or.inl (by decide +kernel)
theorem prep33_105 : Prepared 33 105 := Or.inl (by decide +kernel)
theorem prep33_106 : Prepared 33 106 := Or.inl (by decide +kernel)
theorem prep33_107 : Prepared 33 107 := Or.inl (by decide +kernel)
theorem prep33_108 : Prepared 33 108 := Or.inl (by decide +kernel)
theorem prep33_109 : Prepared 33 109 := Or.inl (by decide +kernel)
theorem prep33_110 : Prepared 33 110 := Or.inl (by decide +kernel)
theorem prep33_111 : Prepared 33 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
