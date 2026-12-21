import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base22_96 : Nat := baseWord 22 96
theorem init22_96 : initialOK (boxAt 22 96) (cachedGrid 22 96) base22_96 = true ∧
    basicTree 22 96 base22_96 = true := by
  have h : (initialOK (boxAt 22 96) (cachedGrid 22 96) base22_96 &&
      basicTree 22 96 base22_96) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_96 : Prepared 22 96 := Or.inr ⟨base22_96,init22_96⟩
theorem prep22_97 : Prepared 22 97 := Or.inl (by decide +kernel)
theorem prep22_98 : Prepared 22 98 := Or.inl (by decide +kernel)
theorem prep22_99 : Prepared 22 99 := Or.inl (by decide +kernel)
theorem prep22_100 : Prepared 22 100 := Or.inl (by decide +kernel)
theorem prep22_101 : Prepared 22 101 := Or.inl (by decide +kernel)
theorem prep22_102 : Prepared 22 102 := Or.inl (by decide +kernel)
theorem prep22_103 : Prepared 22 103 := Or.inl (by decide +kernel)
theorem prep22_104 : Prepared 22 104 := Or.inl (by decide +kernel)
theorem prep22_105 : Prepared 22 105 := Or.inl (by decide +kernel)
theorem prep22_106 : Prepared 22 106 := Or.inl (by decide +kernel)
theorem prep22_107 : Prepared 22 107 := Or.inl (by decide +kernel)
theorem prep22_108 : Prepared 22 108 := Or.inl (by decide +kernel)
theorem prep22_109 : Prepared 22 109 := Or.inl (by decide +kernel)
theorem prep22_110 : Prepared 22 110 := Or.inl (by decide +kernel)
theorem prep22_111 : Prepared 22 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
