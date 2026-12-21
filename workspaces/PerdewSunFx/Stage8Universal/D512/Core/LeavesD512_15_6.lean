import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base15_96 : Nat := baseWord 15 96
theorem init15_96 : initialOK (boxAt 15 96) (cachedGrid 15 96) base15_96 = true ∧
    basicTree 15 96 base15_96 = true := by
  have h : (initialOK (boxAt 15 96) (cachedGrid 15 96) base15_96 &&
      basicTree 15 96 base15_96) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_96 : Prepared 15 96 := Or.inr ⟨base15_96,init15_96⟩
theorem prep15_97 : Prepared 15 97 := Or.inl (by decide +kernel)
theorem prep15_98 : Prepared 15 98 := Or.inl (by decide +kernel)
theorem prep15_99 : Prepared 15 99 := Or.inl (by decide +kernel)
theorem prep15_100 : Prepared 15 100 := Or.inl (by decide +kernel)
theorem prep15_101 : Prepared 15 101 := Or.inl (by decide +kernel)
theorem prep15_102 : Prepared 15 102 := Or.inl (by decide +kernel)
theorem prep15_103 : Prepared 15 103 := Or.inl (by decide +kernel)
theorem prep15_104 : Prepared 15 104 := Or.inl (by decide +kernel)
theorem prep15_105 : Prepared 15 105 := Or.inl (by decide +kernel)
theorem prep15_106 : Prepared 15 106 := Or.inl (by decide +kernel)
theorem prep15_107 : Prepared 15 107 := Or.inl (by decide +kernel)
theorem prep15_108 : Prepared 15 108 := Or.inl (by decide +kernel)
theorem prep15_109 : Prepared 15 109 := Or.inl (by decide +kernel)
theorem prep15_110 : Prepared 15 110 := Or.inl (by decide +kernel)
theorem prep15_111 : Prepared 15 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
