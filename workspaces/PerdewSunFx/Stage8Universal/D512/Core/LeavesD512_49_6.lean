import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base49_96 : Nat := baseWord 49 96
theorem init49_96 : initialOK (boxAt 49 96) (cachedGrid 49 96) base49_96 = true ∧
    basicTree 49 96 base49_96 = true := by
  have h : (initialOK (boxAt 49 96) (cachedGrid 49 96) base49_96 &&
      basicTree 49 96 base49_96) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_96 : Prepared 49 96 := Or.inr ⟨base49_96,init49_96⟩
theorem prep49_97 : Prepared 49 97 := Or.inl (by decide +kernel)
theorem prep49_98 : Prepared 49 98 := Or.inl (by decide +kernel)
theorem prep49_99 : Prepared 49 99 := Or.inl (by decide +kernel)
theorem prep49_100 : Prepared 49 100 := Or.inl (by decide +kernel)
theorem prep49_101 : Prepared 49 101 := Or.inl (by decide +kernel)
theorem prep49_102 : Prepared 49 102 := Or.inl (by decide +kernel)
theorem prep49_103 : Prepared 49 103 := Or.inl (by decide +kernel)
theorem prep49_104 : Prepared 49 104 := Or.inl (by decide +kernel)
theorem prep49_105 : Prepared 49 105 := Or.inl (by decide +kernel)
theorem prep49_106 : Prepared 49 106 := Or.inl (by decide +kernel)
theorem prep49_107 : Prepared 49 107 := Or.inl (by decide +kernel)
theorem prep49_108 : Prepared 49 108 := Or.inl (by decide +kernel)
theorem prep49_109 : Prepared 49 109 := Or.inl (by decide +kernel)
theorem prep49_110 : Prepared 49 110 := Or.inl (by decide +kernel)
theorem prep49_111 : Prepared 49 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
