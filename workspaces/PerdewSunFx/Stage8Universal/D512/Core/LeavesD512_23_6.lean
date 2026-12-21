import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base23_96 : Nat := baseWord 23 96
theorem init23_96 : initialOK (boxAt 23 96) (cachedGrid 23 96) base23_96 = true ∧
    basicTree 23 96 base23_96 = true := by
  have h : (initialOK (boxAt 23 96) (cachedGrid 23 96) base23_96 &&
      basicTree 23 96 base23_96) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_96 : Prepared 23 96 := Or.inr ⟨base23_96,init23_96⟩
theorem prep23_97 : Prepared 23 97 := Or.inl (by decide +kernel)
theorem prep23_98 : Prepared 23 98 := Or.inl (by decide +kernel)
theorem prep23_99 : Prepared 23 99 := Or.inl (by decide +kernel)
theorem prep23_100 : Prepared 23 100 := Or.inl (by decide +kernel)
theorem prep23_101 : Prepared 23 101 := Or.inl (by decide +kernel)
theorem prep23_102 : Prepared 23 102 := Or.inl (by decide +kernel)
theorem prep23_103 : Prepared 23 103 := Or.inl (by decide +kernel)
theorem prep23_104 : Prepared 23 104 := Or.inl (by decide +kernel)
theorem prep23_105 : Prepared 23 105 := Or.inl (by decide +kernel)
theorem prep23_106 : Prepared 23 106 := Or.inl (by decide +kernel)
theorem prep23_107 : Prepared 23 107 := Or.inl (by decide +kernel)
theorem prep23_108 : Prepared 23 108 := Or.inl (by decide +kernel)
theorem prep23_109 : Prepared 23 109 := Or.inl (by decide +kernel)
theorem prep23_110 : Prepared 23 110 := Or.inl (by decide +kernel)
theorem prep23_111 : Prepared 23 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
