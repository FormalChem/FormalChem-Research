import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base47_96 : Nat := baseWord 47 96
theorem init47_96 : initialOK (boxAt 47 96) (cachedGrid 47 96) base47_96 = true ∧
    basicTree 47 96 base47_96 = true := by
  have h : (initialOK (boxAt 47 96) (cachedGrid 47 96) base47_96 &&
      basicTree 47 96 base47_96) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_96 : Prepared 47 96 := Or.inr ⟨base47_96,init47_96⟩
theorem prep47_97 : Prepared 47 97 := Or.inl (by decide +kernel)
theorem prep47_98 : Prepared 47 98 := Or.inl (by decide +kernel)
theorem prep47_99 : Prepared 47 99 := Or.inl (by decide +kernel)
theorem prep47_100 : Prepared 47 100 := Or.inl (by decide +kernel)
theorem prep47_101 : Prepared 47 101 := Or.inl (by decide +kernel)
theorem prep47_102 : Prepared 47 102 := Or.inl (by decide +kernel)
theorem prep47_103 : Prepared 47 103 := Or.inl (by decide +kernel)
theorem prep47_104 : Prepared 47 104 := Or.inl (by decide +kernel)
theorem prep47_105 : Prepared 47 105 := Or.inl (by decide +kernel)
theorem prep47_106 : Prepared 47 106 := Or.inl (by decide +kernel)
theorem prep47_107 : Prepared 47 107 := Or.inl (by decide +kernel)
theorem prep47_108 : Prepared 47 108 := Or.inl (by decide +kernel)
theorem prep47_109 : Prepared 47 109 := Or.inl (by decide +kernel)
theorem prep47_110 : Prepared 47 110 := Or.inl (by decide +kernel)
theorem prep47_111 : Prepared 47 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
