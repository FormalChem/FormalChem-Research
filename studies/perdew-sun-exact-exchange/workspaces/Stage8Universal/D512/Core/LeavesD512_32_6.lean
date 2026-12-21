import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base32_96 : Nat := baseWord 32 96
theorem init32_96 : initialOK (boxAt 32 96) (cachedGrid 32 96) base32_96 = true ∧
    basicTree 32 96 base32_96 = true := by
  have h : (initialOK (boxAt 32 96) (cachedGrid 32 96) base32_96 &&
      basicTree 32 96 base32_96) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_96 : Prepared 32 96 := Or.inr ⟨base32_96,init32_96⟩
theorem prep32_97 : Prepared 32 97 := Or.inl (by decide +kernel)
theorem prep32_98 : Prepared 32 98 := Or.inl (by decide +kernel)
theorem prep32_99 : Prepared 32 99 := Or.inl (by decide +kernel)
theorem prep32_100 : Prepared 32 100 := Or.inl (by decide +kernel)
theorem prep32_101 : Prepared 32 101 := Or.inl (by decide +kernel)
theorem prep32_102 : Prepared 32 102 := Or.inl (by decide +kernel)
theorem prep32_103 : Prepared 32 103 := Or.inl (by decide +kernel)
theorem prep32_104 : Prepared 32 104 := Or.inl (by decide +kernel)
theorem prep32_105 : Prepared 32 105 := Or.inl (by decide +kernel)
theorem prep32_106 : Prepared 32 106 := Or.inl (by decide +kernel)
theorem prep32_107 : Prepared 32 107 := Or.inl (by decide +kernel)
theorem prep32_108 : Prepared 32 108 := Or.inl (by decide +kernel)
theorem prep32_109 : Prepared 32 109 := Or.inl (by decide +kernel)
theorem prep32_110 : Prepared 32 110 := Or.inl (by decide +kernel)
theorem prep32_111 : Prepared 32 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
