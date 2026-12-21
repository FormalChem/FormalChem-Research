import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_96 : Nat := baseWord 6 96
theorem init6_96 : initialOK (boxAt 6 96) (cachedGrid 6 96) base6_96 = true ∧
    basicTree 6 96 base6_96 = true := by
  have h : (initialOK (boxAt 6 96) (cachedGrid 6 96) base6_96 &&
      basicTree 6 96 base6_96) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_96 : Prepared 6 96 := Or.inr ⟨base6_96,init6_96⟩
theorem prep6_97 : Prepared 6 97 := Or.inl (by decide +kernel)
theorem prep6_98 : Prepared 6 98 := Or.inl (by decide +kernel)
theorem prep6_99 : Prepared 6 99 := Or.inl (by decide +kernel)
theorem prep6_100 : Prepared 6 100 := Or.inl (by decide +kernel)
theorem prep6_101 : Prepared 6 101 := Or.inl (by decide +kernel)
theorem prep6_102 : Prepared 6 102 := Or.inl (by decide +kernel)
theorem prep6_103 : Prepared 6 103 := Or.inl (by decide +kernel)
theorem prep6_104 : Prepared 6 104 := Or.inl (by decide +kernel)
theorem prep6_105 : Prepared 6 105 := Or.inl (by decide +kernel)
theorem prep6_106 : Prepared 6 106 := Or.inl (by decide +kernel)
theorem prep6_107 : Prepared 6 107 := Or.inl (by decide +kernel)
theorem prep6_108 : Prepared 6 108 := Or.inl (by decide +kernel)
theorem prep6_109 : Prepared 6 109 := Or.inl (by decide +kernel)
theorem prep6_110 : Prepared 6 110 := Or.inl (by decide +kernel)
theorem prep6_111 : Prepared 6 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
