import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_96 : Nat := baseWord 5 96
theorem init5_96 : initialOK (boxAt 5 96) (cachedGrid 5 96) base5_96 = true ∧
    basicTree 5 96 base5_96 = true := by
  have h : (initialOK (boxAt 5 96) (cachedGrid 5 96) base5_96 &&
      basicTree 5 96 base5_96) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_96 : Prepared 5 96 := Or.inr ⟨base5_96,init5_96⟩
theorem prep5_97 : Prepared 5 97 := Or.inl (by decide +kernel)
theorem prep5_98 : Prepared 5 98 := Or.inl (by decide +kernel)
theorem prep5_99 : Prepared 5 99 := Or.inl (by decide +kernel)
theorem prep5_100 : Prepared 5 100 := Or.inl (by decide +kernel)
theorem prep5_101 : Prepared 5 101 := Or.inl (by decide +kernel)
theorem prep5_102 : Prepared 5 102 := Or.inl (by decide +kernel)
theorem prep5_103 : Prepared 5 103 := Or.inl (by decide +kernel)
theorem prep5_104 : Prepared 5 104 := Or.inl (by decide +kernel)
theorem prep5_105 : Prepared 5 105 := Or.inl (by decide +kernel)
theorem prep5_106 : Prepared 5 106 := Or.inl (by decide +kernel)
theorem prep5_107 : Prepared 5 107 := Or.inl (by decide +kernel)
theorem prep5_108 : Prepared 5 108 := Or.inl (by decide +kernel)
theorem prep5_109 : Prepared 5 109 := Or.inl (by decide +kernel)
theorem prep5_110 : Prepared 5 110 := Or.inl (by decide +kernel)
theorem prep5_111 : Prepared 5 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
