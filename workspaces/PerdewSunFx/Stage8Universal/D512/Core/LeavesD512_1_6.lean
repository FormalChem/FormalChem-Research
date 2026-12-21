import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_96 : Nat := baseWord 1 96
theorem init1_96 : initialOK (boxAt 1 96) (cachedGrid 1 96) base1_96 = true ∧
    basicTree 1 96 base1_96 = true := by
  have h : (initialOK (boxAt 1 96) (cachedGrid 1 96) base1_96 &&
      basicTree 1 96 base1_96) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_96 : Prepared 1 96 := Or.inr ⟨base1_96,init1_96⟩
theorem prep1_97 : Prepared 1 97 := Or.inl (by decide +kernel)
theorem prep1_98 : Prepared 1 98 := Or.inl (by decide +kernel)
theorem prep1_99 : Prepared 1 99 := Or.inl (by decide +kernel)
theorem prep1_100 : Prepared 1 100 := Or.inl (by decide +kernel)
theorem prep1_101 : Prepared 1 101 := Or.inl (by decide +kernel)
theorem prep1_102 : Prepared 1 102 := Or.inl (by decide +kernel)
theorem prep1_103 : Prepared 1 103 := Or.inl (by decide +kernel)
theorem prep1_104 : Prepared 1 104 := Or.inl (by decide +kernel)
theorem prep1_105 : Prepared 1 105 := Or.inl (by decide +kernel)
theorem prep1_106 : Prepared 1 106 := Or.inl (by decide +kernel)
theorem prep1_107 : Prepared 1 107 := Or.inl (by decide +kernel)
theorem prep1_108 : Prepared 1 108 := Or.inl (by decide +kernel)
theorem prep1_109 : Prepared 1 109 := Or.inl (by decide +kernel)
theorem prep1_110 : Prepared 1 110 := Or.inl (by decide +kernel)
theorem prep1_111 : Prepared 1 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
