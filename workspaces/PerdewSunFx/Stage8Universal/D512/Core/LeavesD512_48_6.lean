import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base48_96 : Nat := baseWord 48 96
theorem init48_96 : initialOK (boxAt 48 96) (cachedGrid 48 96) base48_96 = true ∧
    basicTree 48 96 base48_96 = true := by
  have h : (initialOK (boxAt 48 96) (cachedGrid 48 96) base48_96 &&
      basicTree 48 96 base48_96) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_96 : Prepared 48 96 := Or.inr ⟨base48_96,init48_96⟩
theorem prep48_97 : Prepared 48 97 := Or.inl (by decide +kernel)
theorem prep48_98 : Prepared 48 98 := Or.inl (by decide +kernel)
theorem prep48_99 : Prepared 48 99 := Or.inl (by decide +kernel)
theorem prep48_100 : Prepared 48 100 := Or.inl (by decide +kernel)
theorem prep48_101 : Prepared 48 101 := Or.inl (by decide +kernel)
theorem prep48_102 : Prepared 48 102 := Or.inl (by decide +kernel)
theorem prep48_103 : Prepared 48 103 := Or.inl (by decide +kernel)
theorem prep48_104 : Prepared 48 104 := Or.inl (by decide +kernel)
theorem prep48_105 : Prepared 48 105 := Or.inl (by decide +kernel)
theorem prep48_106 : Prepared 48 106 := Or.inl (by decide +kernel)
theorem prep48_107 : Prepared 48 107 := Or.inl (by decide +kernel)
theorem prep48_108 : Prepared 48 108 := Or.inl (by decide +kernel)
theorem prep48_109 : Prepared 48 109 := Or.inl (by decide +kernel)
theorem prep48_110 : Prepared 48 110 := Or.inl (by decide +kernel)
theorem prep48_111 : Prepared 48 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
