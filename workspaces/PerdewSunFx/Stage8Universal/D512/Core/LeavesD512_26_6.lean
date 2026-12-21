import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base26_96 : Nat := baseWord 26 96
theorem init26_96 : initialOK (boxAt 26 96) (cachedGrid 26 96) base26_96 = true ∧
    basicTree 26 96 base26_96 = true := by
  have h : (initialOK (boxAt 26 96) (cachedGrid 26 96) base26_96 &&
      basicTree 26 96 base26_96) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_96 : Prepared 26 96 := Or.inr ⟨base26_96,init26_96⟩
theorem prep26_97 : Prepared 26 97 := Or.inl (by decide +kernel)
theorem prep26_98 : Prepared 26 98 := Or.inl (by decide +kernel)
theorem prep26_99 : Prepared 26 99 := Or.inl (by decide +kernel)
theorem prep26_100 : Prepared 26 100 := Or.inl (by decide +kernel)
theorem prep26_101 : Prepared 26 101 := Or.inl (by decide +kernel)
theorem prep26_102 : Prepared 26 102 := Or.inl (by decide +kernel)
theorem prep26_103 : Prepared 26 103 := Or.inl (by decide +kernel)
theorem prep26_104 : Prepared 26 104 := Or.inl (by decide +kernel)
theorem prep26_105 : Prepared 26 105 := Or.inl (by decide +kernel)
theorem prep26_106 : Prepared 26 106 := Or.inl (by decide +kernel)
theorem prep26_107 : Prepared 26 107 := Or.inl (by decide +kernel)
theorem prep26_108 : Prepared 26 108 := Or.inl (by decide +kernel)
theorem prep26_109 : Prepared 26 109 := Or.inl (by decide +kernel)
theorem prep26_110 : Prepared 26 110 := Or.inl (by decide +kernel)
theorem prep26_111 : Prepared 26 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
