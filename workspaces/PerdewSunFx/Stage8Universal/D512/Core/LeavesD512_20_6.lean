import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base20_96 : Nat := baseWord 20 96
theorem init20_96 : initialOK (boxAt 20 96) (cachedGrid 20 96) base20_96 = true ∧
    basicTree 20 96 base20_96 = true := by
  have h : (initialOK (boxAt 20 96) (cachedGrid 20 96) base20_96 &&
      basicTree 20 96 base20_96) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_96 : Prepared 20 96 := Or.inr ⟨base20_96,init20_96⟩
theorem prep20_97 : Prepared 20 97 := Or.inl (by decide +kernel)
theorem prep20_98 : Prepared 20 98 := Or.inl (by decide +kernel)
theorem prep20_99 : Prepared 20 99 := Or.inl (by decide +kernel)
theorem prep20_100 : Prepared 20 100 := Or.inl (by decide +kernel)
theorem prep20_101 : Prepared 20 101 := Or.inl (by decide +kernel)
theorem prep20_102 : Prepared 20 102 := Or.inl (by decide +kernel)
theorem prep20_103 : Prepared 20 103 := Or.inl (by decide +kernel)
theorem prep20_104 : Prepared 20 104 := Or.inl (by decide +kernel)
theorem prep20_105 : Prepared 20 105 := Or.inl (by decide +kernel)
theorem prep20_106 : Prepared 20 106 := Or.inl (by decide +kernel)
theorem prep20_107 : Prepared 20 107 := Or.inl (by decide +kernel)
theorem prep20_108 : Prepared 20 108 := Or.inl (by decide +kernel)
theorem prep20_109 : Prepared 20 109 := Or.inl (by decide +kernel)
theorem prep20_110 : Prepared 20 110 := Or.inl (by decide +kernel)
theorem prep20_111 : Prepared 20 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
