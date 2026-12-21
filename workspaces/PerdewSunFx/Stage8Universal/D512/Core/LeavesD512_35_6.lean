import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base35_96 : Nat := baseWord 35 96
theorem init35_96 : initialOK (boxAt 35 96) (cachedGrid 35 96) base35_96 = true ∧
    basicTree 35 96 base35_96 = true := by
  have h : (initialOK (boxAt 35 96) (cachedGrid 35 96) base35_96 &&
      basicTree 35 96 base35_96) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_96 : Prepared 35 96 := Or.inr ⟨base35_96,init35_96⟩
theorem prep35_97 : Prepared 35 97 := Or.inl (by decide +kernel)
theorem prep35_98 : Prepared 35 98 := Or.inl (by decide +kernel)
theorem prep35_99 : Prepared 35 99 := Or.inl (by decide +kernel)
theorem prep35_100 : Prepared 35 100 := Or.inl (by decide +kernel)
theorem prep35_101 : Prepared 35 101 := Or.inl (by decide +kernel)
theorem prep35_102 : Prepared 35 102 := Or.inl (by decide +kernel)
theorem prep35_103 : Prepared 35 103 := Or.inl (by decide +kernel)
theorem prep35_104 : Prepared 35 104 := Or.inl (by decide +kernel)
theorem prep35_105 : Prepared 35 105 := Or.inl (by decide +kernel)
theorem prep35_106 : Prepared 35 106 := Or.inl (by decide +kernel)
theorem prep35_107 : Prepared 35 107 := Or.inl (by decide +kernel)
theorem prep35_108 : Prepared 35 108 := Or.inl (by decide +kernel)
theorem prep35_109 : Prepared 35 109 := Or.inl (by decide +kernel)
theorem prep35_110 : Prepared 35 110 := Or.inl (by decide +kernel)
theorem prep35_111 : Prepared 35 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
