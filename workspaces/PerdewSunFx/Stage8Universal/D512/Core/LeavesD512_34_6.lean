import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base34_96 : Nat := baseWord 34 96
theorem init34_96 : initialOK (boxAt 34 96) (cachedGrid 34 96) base34_96 = true ∧
    basicTree 34 96 base34_96 = true := by
  have h : (initialOK (boxAt 34 96) (cachedGrid 34 96) base34_96 &&
      basicTree 34 96 base34_96) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_96 : Prepared 34 96 := Or.inr ⟨base34_96,init34_96⟩
theorem prep34_97 : Prepared 34 97 := Or.inl (by decide +kernel)
theorem prep34_98 : Prepared 34 98 := Or.inl (by decide +kernel)
theorem prep34_99 : Prepared 34 99 := Or.inl (by decide +kernel)
theorem prep34_100 : Prepared 34 100 := Or.inl (by decide +kernel)
theorem prep34_101 : Prepared 34 101 := Or.inl (by decide +kernel)
theorem prep34_102 : Prepared 34 102 := Or.inl (by decide +kernel)
theorem prep34_103 : Prepared 34 103 := Or.inl (by decide +kernel)
theorem prep34_104 : Prepared 34 104 := Or.inl (by decide +kernel)
theorem prep34_105 : Prepared 34 105 := Or.inl (by decide +kernel)
theorem prep34_106 : Prepared 34 106 := Or.inl (by decide +kernel)
theorem prep34_107 : Prepared 34 107 := Or.inl (by decide +kernel)
theorem prep34_108 : Prepared 34 108 := Or.inl (by decide +kernel)
theorem prep34_109 : Prepared 34 109 := Or.inl (by decide +kernel)
theorem prep34_110 : Prepared 34 110 := Or.inl (by decide +kernel)
theorem prep34_111 : Prepared 34 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
