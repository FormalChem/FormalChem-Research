import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_96 : Nat := baseWord 0 96
theorem init0_96 : initialOK (boxAt 0 96) (cachedGrid 0 96) base0_96 = true ∧
    basicTree 0 96 base0_96 = true := by
  have h : (initialOK (boxAt 0 96) (cachedGrid 0 96) base0_96 &&
      basicTree 0 96 base0_96) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_96 : Prepared 0 96 := Or.inr ⟨base0_96,init0_96⟩
theorem prep0_97 : Prepared 0 97 := Or.inl (by decide +kernel)
theorem prep0_98 : Prepared 0 98 := Or.inl (by decide +kernel)
theorem prep0_99 : Prepared 0 99 := Or.inl (by decide +kernel)
theorem prep0_100 : Prepared 0 100 := Or.inl (by decide +kernel)
theorem prep0_101 : Prepared 0 101 := Or.inl (by decide +kernel)
theorem prep0_102 : Prepared 0 102 := Or.inl (by decide +kernel)
theorem prep0_103 : Prepared 0 103 := Or.inl (by decide +kernel)
theorem prep0_104 : Prepared 0 104 := Or.inl (by decide +kernel)
theorem prep0_105 : Prepared 0 105 := Or.inl (by decide +kernel)
theorem prep0_106 : Prepared 0 106 := Or.inl (by decide +kernel)
theorem prep0_107 : Prepared 0 107 := Or.inl (by decide +kernel)
theorem prep0_108 : Prepared 0 108 := Or.inl (by decide +kernel)
theorem prep0_109 : Prepared 0 109 := Or.inl (by decide +kernel)
theorem prep0_110 : Prepared 0 110 := Or.inl (by decide +kernel)
theorem prep0_111 : Prepared 0 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
