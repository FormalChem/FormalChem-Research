import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base36_96 : Nat := baseWord 36 96
theorem init36_96 : initialOK (boxAt 36 96) (cachedGrid 36 96) base36_96 = true ∧
    basicTree 36 96 base36_96 = true := by
  have h : (initialOK (boxAt 36 96) (cachedGrid 36 96) base36_96 &&
      basicTree 36 96 base36_96) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_96 : Prepared 36 96 := Or.inr ⟨base36_96,init36_96⟩
theorem prep36_97 : Prepared 36 97 := Or.inl (by decide +kernel)
theorem prep36_98 : Prepared 36 98 := Or.inl (by decide +kernel)
theorem prep36_99 : Prepared 36 99 := Or.inl (by decide +kernel)
theorem prep36_100 : Prepared 36 100 := Or.inl (by decide +kernel)
theorem prep36_101 : Prepared 36 101 := Or.inl (by decide +kernel)
theorem prep36_102 : Prepared 36 102 := Or.inl (by decide +kernel)
theorem prep36_103 : Prepared 36 103 := Or.inl (by decide +kernel)
theorem prep36_104 : Prepared 36 104 := Or.inl (by decide +kernel)
theorem prep36_105 : Prepared 36 105 := Or.inl (by decide +kernel)
theorem prep36_106 : Prepared 36 106 := Or.inl (by decide +kernel)
theorem prep36_107 : Prepared 36 107 := Or.inl (by decide +kernel)
theorem prep36_108 : Prepared 36 108 := Or.inl (by decide +kernel)
theorem prep36_109 : Prepared 36 109 := Or.inl (by decide +kernel)
theorem prep36_110 : Prepared 36 110 := Or.inl (by decide +kernel)
theorem prep36_111 : Prepared 36 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
