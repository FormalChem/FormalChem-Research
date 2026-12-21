import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base21_96 : Nat := baseWord 21 96
theorem init21_96 : initialOK (boxAt 21 96) (cachedGrid 21 96) base21_96 = true ∧
    basicTree 21 96 base21_96 = true := by
  have h : (initialOK (boxAt 21 96) (cachedGrid 21 96) base21_96 &&
      basicTree 21 96 base21_96) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_96 : Prepared 21 96 := Or.inr ⟨base21_96,init21_96⟩
theorem prep21_97 : Prepared 21 97 := Or.inl (by decide +kernel)
theorem prep21_98 : Prepared 21 98 := Or.inl (by decide +kernel)
theorem prep21_99 : Prepared 21 99 := Or.inl (by decide +kernel)
theorem prep21_100 : Prepared 21 100 := Or.inl (by decide +kernel)
theorem prep21_101 : Prepared 21 101 := Or.inl (by decide +kernel)
theorem prep21_102 : Prepared 21 102 := Or.inl (by decide +kernel)
theorem prep21_103 : Prepared 21 103 := Or.inl (by decide +kernel)
theorem prep21_104 : Prepared 21 104 := Or.inl (by decide +kernel)
theorem prep21_105 : Prepared 21 105 := Or.inl (by decide +kernel)
theorem prep21_106 : Prepared 21 106 := Or.inl (by decide +kernel)
theorem prep21_107 : Prepared 21 107 := Or.inl (by decide +kernel)
theorem prep21_108 : Prepared 21 108 := Or.inl (by decide +kernel)
theorem prep21_109 : Prepared 21 109 := Or.inl (by decide +kernel)
theorem prep21_110 : Prepared 21 110 := Or.inl (by decide +kernel)
theorem prep21_111 : Prepared 21 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
