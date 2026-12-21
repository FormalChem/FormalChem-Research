import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base24_96 : Nat := baseWord 24 96
theorem init24_96 : initialOK (boxAt 24 96) (cachedGrid 24 96) base24_96 = true ∧
    basicTree 24 96 base24_96 = true := by
  have h : (initialOK (boxAt 24 96) (cachedGrid 24 96) base24_96 &&
      basicTree 24 96 base24_96) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_96 : Prepared 24 96 := Or.inr ⟨base24_96,init24_96⟩
theorem prep24_97 : Prepared 24 97 := Or.inl (by decide +kernel)
theorem prep24_98 : Prepared 24 98 := Or.inl (by decide +kernel)
theorem prep24_99 : Prepared 24 99 := Or.inl (by decide +kernel)
theorem prep24_100 : Prepared 24 100 := Or.inl (by decide +kernel)
theorem prep24_101 : Prepared 24 101 := Or.inl (by decide +kernel)
theorem prep24_102 : Prepared 24 102 := Or.inl (by decide +kernel)
theorem prep24_103 : Prepared 24 103 := Or.inl (by decide +kernel)
theorem prep24_104 : Prepared 24 104 := Or.inl (by decide +kernel)
theorem prep24_105 : Prepared 24 105 := Or.inl (by decide +kernel)
theorem prep24_106 : Prepared 24 106 := Or.inl (by decide +kernel)
theorem prep24_107 : Prepared 24 107 := Or.inl (by decide +kernel)
theorem prep24_108 : Prepared 24 108 := Or.inl (by decide +kernel)
theorem prep24_109 : Prepared 24 109 := Or.inl (by decide +kernel)
theorem prep24_110 : Prepared 24 110 := Or.inl (by decide +kernel)
theorem prep24_111 : Prepared 24 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
