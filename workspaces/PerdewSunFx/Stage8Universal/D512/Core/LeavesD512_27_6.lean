import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base27_96 : Nat := baseWord 27 96
theorem init27_96 : initialOK (boxAt 27 96) (cachedGrid 27 96) base27_96 = true ∧
    basicTree 27 96 base27_96 = true := by
  have h : (initialOK (boxAt 27 96) (cachedGrid 27 96) base27_96 &&
      basicTree 27 96 base27_96) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_96 : Prepared 27 96 := Or.inr ⟨base27_96,init27_96⟩
theorem prep27_97 : Prepared 27 97 := Or.inl (by decide +kernel)
theorem prep27_98 : Prepared 27 98 := Or.inl (by decide +kernel)
theorem prep27_99 : Prepared 27 99 := Or.inl (by decide +kernel)
theorem prep27_100 : Prepared 27 100 := Or.inl (by decide +kernel)
theorem prep27_101 : Prepared 27 101 := Or.inl (by decide +kernel)
theorem prep27_102 : Prepared 27 102 := Or.inl (by decide +kernel)
theorem prep27_103 : Prepared 27 103 := Or.inl (by decide +kernel)
theorem prep27_104 : Prepared 27 104 := Or.inl (by decide +kernel)
theorem prep27_105 : Prepared 27 105 := Or.inl (by decide +kernel)
theorem prep27_106 : Prepared 27 106 := Or.inl (by decide +kernel)
theorem prep27_107 : Prepared 27 107 := Or.inl (by decide +kernel)
theorem prep27_108 : Prepared 27 108 := Or.inl (by decide +kernel)
theorem prep27_109 : Prepared 27 109 := Or.inl (by decide +kernel)
theorem prep27_110 : Prepared 27 110 := Or.inl (by decide +kernel)
theorem prep27_111 : Prepared 27 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
