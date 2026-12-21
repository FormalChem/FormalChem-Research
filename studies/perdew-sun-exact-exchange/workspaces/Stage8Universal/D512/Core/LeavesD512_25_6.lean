import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base25_96 : Nat := baseWord 25 96
theorem init25_96 : initialOK (boxAt 25 96) (cachedGrid 25 96) base25_96 = true ∧
    basicTree 25 96 base25_96 = true := by
  have h : (initialOK (boxAt 25 96) (cachedGrid 25 96) base25_96 &&
      basicTree 25 96 base25_96) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_96 : Prepared 25 96 := Or.inr ⟨base25_96,init25_96⟩
theorem prep25_97 : Prepared 25 97 := Or.inl (by decide +kernel)
theorem prep25_98 : Prepared 25 98 := Or.inl (by decide +kernel)
theorem prep25_99 : Prepared 25 99 := Or.inl (by decide +kernel)
theorem prep25_100 : Prepared 25 100 := Or.inl (by decide +kernel)
theorem prep25_101 : Prepared 25 101 := Or.inl (by decide +kernel)
theorem prep25_102 : Prepared 25 102 := Or.inl (by decide +kernel)
theorem prep25_103 : Prepared 25 103 := Or.inl (by decide +kernel)
theorem prep25_104 : Prepared 25 104 := Or.inl (by decide +kernel)
theorem prep25_105 : Prepared 25 105 := Or.inl (by decide +kernel)
theorem prep25_106 : Prepared 25 106 := Or.inl (by decide +kernel)
theorem prep25_107 : Prepared 25 107 := Or.inl (by decide +kernel)
theorem prep25_108 : Prepared 25 108 := Or.inl (by decide +kernel)
theorem prep25_109 : Prepared 25 109 := Or.inl (by decide +kernel)
theorem prep25_110 : Prepared 25 110 := Or.inl (by decide +kernel)
theorem prep25_111 : Prepared 25 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
