import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_96 : Nat := baseWord 9 96
theorem init9_96 : initialOK (boxAt 9 96) (cachedGrid 9 96) base9_96 = true ∧
    basicTree 9 96 base9_96 = true := by
  have h : (initialOK (boxAt 9 96) (cachedGrid 9 96) base9_96 &&
      basicTree 9 96 base9_96) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_96 : Prepared 9 96 := Or.inr ⟨base9_96,init9_96⟩
theorem prep9_97 : Prepared 9 97 := Or.inl (by decide +kernel)
theorem prep9_98 : Prepared 9 98 := Or.inl (by decide +kernel)
theorem prep9_99 : Prepared 9 99 := Or.inl (by decide +kernel)
theorem prep9_100 : Prepared 9 100 := Or.inl (by decide +kernel)
theorem prep9_101 : Prepared 9 101 := Or.inl (by decide +kernel)
theorem prep9_102 : Prepared 9 102 := Or.inl (by decide +kernel)
theorem prep9_103 : Prepared 9 103 := Or.inl (by decide +kernel)
theorem prep9_104 : Prepared 9 104 := Or.inl (by decide +kernel)
theorem prep9_105 : Prepared 9 105 := Or.inl (by decide +kernel)
theorem prep9_106 : Prepared 9 106 := Or.inl (by decide +kernel)
theorem prep9_107 : Prepared 9 107 := Or.inl (by decide +kernel)
theorem prep9_108 : Prepared 9 108 := Or.inl (by decide +kernel)
theorem prep9_109 : Prepared 9 109 := Or.inl (by decide +kernel)
theorem prep9_110 : Prepared 9 110 := Or.inl (by decide +kernel)
theorem prep9_111 : Prepared 9 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
