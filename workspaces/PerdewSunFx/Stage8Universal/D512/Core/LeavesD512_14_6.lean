import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base14_96 : Nat := baseWord 14 96
theorem init14_96 : initialOK (boxAt 14 96) (cachedGrid 14 96) base14_96 = true ∧
    basicTree 14 96 base14_96 = true := by
  have h : (initialOK (boxAt 14 96) (cachedGrid 14 96) base14_96 &&
      basicTree 14 96 base14_96) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_96 : Prepared 14 96 := Or.inr ⟨base14_96,init14_96⟩
theorem prep14_97 : Prepared 14 97 := Or.inl (by decide +kernel)
theorem prep14_98 : Prepared 14 98 := Or.inl (by decide +kernel)
theorem prep14_99 : Prepared 14 99 := Or.inl (by decide +kernel)
theorem prep14_100 : Prepared 14 100 := Or.inl (by decide +kernel)
theorem prep14_101 : Prepared 14 101 := Or.inl (by decide +kernel)
theorem prep14_102 : Prepared 14 102 := Or.inl (by decide +kernel)
theorem prep14_103 : Prepared 14 103 := Or.inl (by decide +kernel)
theorem prep14_104 : Prepared 14 104 := Or.inl (by decide +kernel)
theorem prep14_105 : Prepared 14 105 := Or.inl (by decide +kernel)
theorem prep14_106 : Prepared 14 106 := Or.inl (by decide +kernel)
theorem prep14_107 : Prepared 14 107 := Or.inl (by decide +kernel)
theorem prep14_108 : Prepared 14 108 := Or.inl (by decide +kernel)
theorem prep14_109 : Prepared 14 109 := Or.inl (by decide +kernel)
theorem prep14_110 : Prepared 14 110 := Or.inl (by decide +kernel)
theorem prep14_111 : Prepared 14 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
