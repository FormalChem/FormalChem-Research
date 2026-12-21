import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_96 : Nat := baseWord 7 96
theorem init7_96 : initialOK (boxAt 7 96) (cachedGrid 7 96) base7_96 = true ∧
    basicTree 7 96 base7_96 = true := by
  have h : (initialOK (boxAt 7 96) (cachedGrid 7 96) base7_96 &&
      basicTree 7 96 base7_96) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_96 : Prepared 7 96 := Or.inr ⟨base7_96,init7_96⟩
theorem prep7_97 : Prepared 7 97 := Or.inl (by decide +kernel)
theorem prep7_98 : Prepared 7 98 := Or.inl (by decide +kernel)
theorem prep7_99 : Prepared 7 99 := Or.inl (by decide +kernel)
theorem prep7_100 : Prepared 7 100 := Or.inl (by decide +kernel)
theorem prep7_101 : Prepared 7 101 := Or.inl (by decide +kernel)
theorem prep7_102 : Prepared 7 102 := Or.inl (by decide +kernel)
theorem prep7_103 : Prepared 7 103 := Or.inl (by decide +kernel)
theorem prep7_104 : Prepared 7 104 := Or.inl (by decide +kernel)
theorem prep7_105 : Prepared 7 105 := Or.inl (by decide +kernel)
theorem prep7_106 : Prepared 7 106 := Or.inl (by decide +kernel)
theorem prep7_107 : Prepared 7 107 := Or.inl (by decide +kernel)
theorem prep7_108 : Prepared 7 108 := Or.inl (by decide +kernel)
theorem prep7_109 : Prepared 7 109 := Or.inl (by decide +kernel)
theorem prep7_110 : Prepared 7 110 := Or.inl (by decide +kernel)
theorem prep7_111 : Prepared 7 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
