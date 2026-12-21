import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base42_96 : Nat := baseWord 42 96
theorem init42_96 : initialOK (boxAt 42 96) (cachedGrid 42 96) base42_96 = true ∧
    basicTree 42 96 base42_96 = true := by
  have h : (initialOK (boxAt 42 96) (cachedGrid 42 96) base42_96 &&
      basicTree 42 96 base42_96) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_96 : Prepared 42 96 := Or.inr ⟨base42_96,init42_96⟩
theorem prep42_97 : Prepared 42 97 := Or.inl (by decide +kernel)
theorem prep42_98 : Prepared 42 98 := Or.inl (by decide +kernel)
theorem prep42_99 : Prepared 42 99 := Or.inl (by decide +kernel)
theorem prep42_100 : Prepared 42 100 := Or.inl (by decide +kernel)
theorem prep42_101 : Prepared 42 101 := Or.inl (by decide +kernel)
theorem prep42_102 : Prepared 42 102 := Or.inl (by decide +kernel)
theorem prep42_103 : Prepared 42 103 := Or.inl (by decide +kernel)
theorem prep42_104 : Prepared 42 104 := Or.inl (by decide +kernel)
theorem prep42_105 : Prepared 42 105 := Or.inl (by decide +kernel)
theorem prep42_106 : Prepared 42 106 := Or.inl (by decide +kernel)
theorem prep42_107 : Prepared 42 107 := Or.inl (by decide +kernel)
theorem prep42_108 : Prepared 42 108 := Or.inl (by decide +kernel)
theorem prep42_109 : Prepared 42 109 := Or.inl (by decide +kernel)
theorem prep42_110 : Prepared 42 110 := Or.inl (by decide +kernel)
theorem prep42_111 : Prepared 42 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
