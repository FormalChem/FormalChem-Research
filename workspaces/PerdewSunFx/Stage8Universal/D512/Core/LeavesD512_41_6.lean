import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base41_96 : Nat := baseWord 41 96
theorem init41_96 : initialOK (boxAt 41 96) (cachedGrid 41 96) base41_96 = true ∧
    basicTree 41 96 base41_96 = true := by
  have h : (initialOK (boxAt 41 96) (cachedGrid 41 96) base41_96 &&
      basicTree 41 96 base41_96) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_96 : Prepared 41 96 := Or.inr ⟨base41_96,init41_96⟩
theorem prep41_97 : Prepared 41 97 := Or.inl (by decide +kernel)
theorem prep41_98 : Prepared 41 98 := Or.inl (by decide +kernel)
theorem prep41_99 : Prepared 41 99 := Or.inl (by decide +kernel)
theorem prep41_100 : Prepared 41 100 := Or.inl (by decide +kernel)
theorem prep41_101 : Prepared 41 101 := Or.inl (by decide +kernel)
theorem prep41_102 : Prepared 41 102 := Or.inl (by decide +kernel)
theorem prep41_103 : Prepared 41 103 := Or.inl (by decide +kernel)
theorem prep41_104 : Prepared 41 104 := Or.inl (by decide +kernel)
theorem prep41_105 : Prepared 41 105 := Or.inl (by decide +kernel)
theorem prep41_106 : Prepared 41 106 := Or.inl (by decide +kernel)
theorem prep41_107 : Prepared 41 107 := Or.inl (by decide +kernel)
theorem prep41_108 : Prepared 41 108 := Or.inl (by decide +kernel)
theorem prep41_109 : Prepared 41 109 := Or.inl (by decide +kernel)
theorem prep41_110 : Prepared 41 110 := Or.inl (by decide +kernel)
theorem prep41_111 : Prepared 41 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
