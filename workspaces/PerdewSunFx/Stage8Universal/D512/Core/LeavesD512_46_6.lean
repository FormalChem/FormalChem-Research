import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base46_96 : Nat := baseWord 46 96
theorem init46_96 : initialOK (boxAt 46 96) (cachedGrid 46 96) base46_96 = true ∧
    basicTree 46 96 base46_96 = true := by
  have h : (initialOK (boxAt 46 96) (cachedGrid 46 96) base46_96 &&
      basicTree 46 96 base46_96) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_96 : Prepared 46 96 := Or.inr ⟨base46_96,init46_96⟩
theorem prep46_97 : Prepared 46 97 := Or.inl (by decide +kernel)
theorem prep46_98 : Prepared 46 98 := Or.inl (by decide +kernel)
theorem prep46_99 : Prepared 46 99 := Or.inl (by decide +kernel)
theorem prep46_100 : Prepared 46 100 := Or.inl (by decide +kernel)
theorem prep46_101 : Prepared 46 101 := Or.inl (by decide +kernel)
theorem prep46_102 : Prepared 46 102 := Or.inl (by decide +kernel)
theorem prep46_103 : Prepared 46 103 := Or.inl (by decide +kernel)
theorem prep46_104 : Prepared 46 104 := Or.inl (by decide +kernel)
theorem prep46_105 : Prepared 46 105 := Or.inl (by decide +kernel)
theorem prep46_106 : Prepared 46 106 := Or.inl (by decide +kernel)
theorem prep46_107 : Prepared 46 107 := Or.inl (by decide +kernel)
theorem prep46_108 : Prepared 46 108 := Or.inl (by decide +kernel)
theorem prep46_109 : Prepared 46 109 := Or.inl (by decide +kernel)
theorem prep46_110 : Prepared 46 110 := Or.inl (by decide +kernel)
theorem prep46_111 : Prepared 46 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
