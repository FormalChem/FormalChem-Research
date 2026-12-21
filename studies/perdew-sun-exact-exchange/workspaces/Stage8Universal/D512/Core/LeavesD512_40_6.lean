import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base40_96 : Nat := baseWord 40 96
theorem init40_96 : initialOK (boxAt 40 96) (cachedGrid 40 96) base40_96 = true ∧
    basicTree 40 96 base40_96 = true := by
  have h : (initialOK (boxAt 40 96) (cachedGrid 40 96) base40_96 &&
      basicTree 40 96 base40_96) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_96 : Prepared 40 96 := Or.inr ⟨base40_96,init40_96⟩
theorem prep40_97 : Prepared 40 97 := Or.inl (by decide +kernel)
theorem prep40_98 : Prepared 40 98 := Or.inl (by decide +kernel)
theorem prep40_99 : Prepared 40 99 := Or.inl (by decide +kernel)
theorem prep40_100 : Prepared 40 100 := Or.inl (by decide +kernel)
theorem prep40_101 : Prepared 40 101 := Or.inl (by decide +kernel)
theorem prep40_102 : Prepared 40 102 := Or.inl (by decide +kernel)
theorem prep40_103 : Prepared 40 103 := Or.inl (by decide +kernel)
theorem prep40_104 : Prepared 40 104 := Or.inl (by decide +kernel)
theorem prep40_105 : Prepared 40 105 := Or.inl (by decide +kernel)
theorem prep40_106 : Prepared 40 106 := Or.inl (by decide +kernel)
theorem prep40_107 : Prepared 40 107 := Or.inl (by decide +kernel)
theorem prep40_108 : Prepared 40 108 := Or.inl (by decide +kernel)
theorem prep40_109 : Prepared 40 109 := Or.inl (by decide +kernel)
theorem prep40_110 : Prepared 40 110 := Or.inl (by decide +kernel)
theorem prep40_111 : Prepared 40 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
