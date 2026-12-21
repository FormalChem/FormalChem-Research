import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base28_96 : Nat := baseWord 28 96
theorem init28_96 : initialOK (boxAt 28 96) (cachedGrid 28 96) base28_96 = true ∧
    basicTree 28 96 base28_96 = true := by
  have h : (initialOK (boxAt 28 96) (cachedGrid 28 96) base28_96 &&
      basicTree 28 96 base28_96) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_96 : Prepared 28 96 := Or.inr ⟨base28_96,init28_96⟩
theorem prep28_97 : Prepared 28 97 := Or.inl (by decide +kernel)
theorem prep28_98 : Prepared 28 98 := Or.inl (by decide +kernel)
theorem prep28_99 : Prepared 28 99 := Or.inl (by decide +kernel)
theorem prep28_100 : Prepared 28 100 := Or.inl (by decide +kernel)
theorem prep28_101 : Prepared 28 101 := Or.inl (by decide +kernel)
theorem prep28_102 : Prepared 28 102 := Or.inl (by decide +kernel)
theorem prep28_103 : Prepared 28 103 := Or.inl (by decide +kernel)
theorem prep28_104 : Prepared 28 104 := Or.inl (by decide +kernel)
theorem prep28_105 : Prepared 28 105 := Or.inl (by decide +kernel)
theorem prep28_106 : Prepared 28 106 := Or.inl (by decide +kernel)
theorem prep28_107 : Prepared 28 107 := Or.inl (by decide +kernel)
theorem prep28_108 : Prepared 28 108 := Or.inl (by decide +kernel)
theorem prep28_109 : Prepared 28 109 := Or.inl (by decide +kernel)
theorem prep28_110 : Prepared 28 110 := Or.inl (by decide +kernel)
theorem prep28_111 : Prepared 28 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
