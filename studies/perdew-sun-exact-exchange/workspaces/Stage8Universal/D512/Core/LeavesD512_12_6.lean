import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base12_96 : Nat := baseWord 12 96
theorem init12_96 : initialOK (boxAt 12 96) (cachedGrid 12 96) base12_96 = true ∧
    basicTree 12 96 base12_96 = true := by
  have h : (initialOK (boxAt 12 96) (cachedGrid 12 96) base12_96 &&
      basicTree 12 96 base12_96) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_96 : Prepared 12 96 := Or.inr ⟨base12_96,init12_96⟩
theorem prep12_97 : Prepared 12 97 := Or.inl (by decide +kernel)
theorem prep12_98 : Prepared 12 98 := Or.inl (by decide +kernel)
theorem prep12_99 : Prepared 12 99 := Or.inl (by decide +kernel)
theorem prep12_100 : Prepared 12 100 := Or.inl (by decide +kernel)
theorem prep12_101 : Prepared 12 101 := Or.inl (by decide +kernel)
theorem prep12_102 : Prepared 12 102 := Or.inl (by decide +kernel)
theorem prep12_103 : Prepared 12 103 := Or.inl (by decide +kernel)
theorem prep12_104 : Prepared 12 104 := Or.inl (by decide +kernel)
theorem prep12_105 : Prepared 12 105 := Or.inl (by decide +kernel)
theorem prep12_106 : Prepared 12 106 := Or.inl (by decide +kernel)
theorem prep12_107 : Prepared 12 107 := Or.inl (by decide +kernel)
theorem prep12_108 : Prepared 12 108 := Or.inl (by decide +kernel)
theorem prep12_109 : Prepared 12 109 := Or.inl (by decide +kernel)
theorem prep12_110 : Prepared 12 110 := Or.inl (by decide +kernel)
theorem prep12_111 : Prepared 12 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
