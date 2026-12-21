import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base30_96 : Nat := baseWord 30 96
theorem init30_96 : initialOK (boxAt 30 96) (cachedGrid 30 96) base30_96 = true ∧
    basicTree 30 96 base30_96 = true := by
  have h : (initialOK (boxAt 30 96) (cachedGrid 30 96) base30_96 &&
      basicTree 30 96 base30_96) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_96 : Prepared 30 96 := Or.inr ⟨base30_96,init30_96⟩
theorem prep30_97 : Prepared 30 97 := Or.inl (by decide +kernel)
theorem prep30_98 : Prepared 30 98 := Or.inl (by decide +kernel)
theorem prep30_99 : Prepared 30 99 := Or.inl (by decide +kernel)
theorem prep30_100 : Prepared 30 100 := Or.inl (by decide +kernel)
theorem prep30_101 : Prepared 30 101 := Or.inl (by decide +kernel)
theorem prep30_102 : Prepared 30 102 := Or.inl (by decide +kernel)
theorem prep30_103 : Prepared 30 103 := Or.inl (by decide +kernel)
theorem prep30_104 : Prepared 30 104 := Or.inl (by decide +kernel)
theorem prep30_105 : Prepared 30 105 := Or.inl (by decide +kernel)
theorem prep30_106 : Prepared 30 106 := Or.inl (by decide +kernel)
theorem prep30_107 : Prepared 30 107 := Or.inl (by decide +kernel)
theorem prep30_108 : Prepared 30 108 := Or.inl (by decide +kernel)
theorem prep30_109 : Prepared 30 109 := Or.inl (by decide +kernel)
theorem prep30_110 : Prepared 30 110 := Or.inl (by decide +kernel)
theorem prep30_111 : Prepared 30 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
