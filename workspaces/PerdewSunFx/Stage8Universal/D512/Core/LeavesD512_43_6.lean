import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base43_96 : Nat := baseWord 43 96
theorem init43_96 : initialOK (boxAt 43 96) (cachedGrid 43 96) base43_96 = true ∧
    basicTree 43 96 base43_96 = true := by
  have h : (initialOK (boxAt 43 96) (cachedGrid 43 96) base43_96 &&
      basicTree 43 96 base43_96) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_96 : Prepared 43 96 := Or.inr ⟨base43_96,init43_96⟩
theorem prep43_97 : Prepared 43 97 := Or.inl (by decide +kernel)
theorem prep43_98 : Prepared 43 98 := Or.inl (by decide +kernel)
theorem prep43_99 : Prepared 43 99 := Or.inl (by decide +kernel)
theorem prep43_100 : Prepared 43 100 := Or.inl (by decide +kernel)
theorem prep43_101 : Prepared 43 101 := Or.inl (by decide +kernel)
theorem prep43_102 : Prepared 43 102 := Or.inl (by decide +kernel)
theorem prep43_103 : Prepared 43 103 := Or.inl (by decide +kernel)
theorem prep43_104 : Prepared 43 104 := Or.inl (by decide +kernel)
theorem prep43_105 : Prepared 43 105 := Or.inl (by decide +kernel)
theorem prep43_106 : Prepared 43 106 := Or.inl (by decide +kernel)
theorem prep43_107 : Prepared 43 107 := Or.inl (by decide +kernel)
theorem prep43_108 : Prepared 43 108 := Or.inl (by decide +kernel)
theorem prep43_109 : Prepared 43 109 := Or.inl (by decide +kernel)
theorem prep43_110 : Prepared 43 110 := Or.inl (by decide +kernel)
theorem prep43_111 : Prepared 43 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
