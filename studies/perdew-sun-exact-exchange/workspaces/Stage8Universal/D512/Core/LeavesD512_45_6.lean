import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base45_96 : Nat := baseWord 45 96
theorem init45_96 : initialOK (boxAt 45 96) (cachedGrid 45 96) base45_96 = true ∧
    basicTree 45 96 base45_96 = true := by
  have h : (initialOK (boxAt 45 96) (cachedGrid 45 96) base45_96 &&
      basicTree 45 96 base45_96) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_96 : Prepared 45 96 := Or.inr ⟨base45_96,init45_96⟩
theorem prep45_97 : Prepared 45 97 := Or.inl (by decide +kernel)
theorem prep45_98 : Prepared 45 98 := Or.inl (by decide +kernel)
theorem prep45_99 : Prepared 45 99 := Or.inl (by decide +kernel)
theorem prep45_100 : Prepared 45 100 := Or.inl (by decide +kernel)
theorem prep45_101 : Prepared 45 101 := Or.inl (by decide +kernel)
theorem prep45_102 : Prepared 45 102 := Or.inl (by decide +kernel)
theorem prep45_103 : Prepared 45 103 := Or.inl (by decide +kernel)
theorem prep45_104 : Prepared 45 104 := Or.inl (by decide +kernel)
theorem prep45_105 : Prepared 45 105 := Or.inl (by decide +kernel)
theorem prep45_106 : Prepared 45 106 := Or.inl (by decide +kernel)
theorem prep45_107 : Prepared 45 107 := Or.inl (by decide +kernel)
theorem prep45_108 : Prepared 45 108 := Or.inl (by decide +kernel)
theorem prep45_109 : Prepared 45 109 := Or.inl (by decide +kernel)
theorem prep45_110 : Prepared 45 110 := Or.inl (by decide +kernel)
theorem prep45_111 : Prepared 45 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
