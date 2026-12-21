import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base38_96 : Nat := baseWord 38 96
theorem init38_96 : initialOK (boxAt 38 96) (cachedGrid 38 96) base38_96 = true ∧
    basicTree 38 96 base38_96 = true := by
  have h : (initialOK (boxAt 38 96) (cachedGrid 38 96) base38_96 &&
      basicTree 38 96 base38_96) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 96 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_96 : Prepared 38 96 := Or.inr ⟨base38_96,init38_96⟩
theorem prep38_97 : Prepared 38 97 := Or.inl (by decide +kernel)
theorem prep38_98 : Prepared 38 98 := Or.inl (by decide +kernel)
theorem prep38_99 : Prepared 38 99 := Or.inl (by decide +kernel)
theorem prep38_100 : Prepared 38 100 := Or.inl (by decide +kernel)
theorem prep38_101 : Prepared 38 101 := Or.inl (by decide +kernel)
theorem prep38_102 : Prepared 38 102 := Or.inl (by decide +kernel)
theorem prep38_103 : Prepared 38 103 := Or.inl (by decide +kernel)
theorem prep38_104 : Prepared 38 104 := Or.inl (by decide +kernel)
theorem prep38_105 : Prepared 38 105 := Or.inl (by decide +kernel)
theorem prep38_106 : Prepared 38 106 := Or.inl (by decide +kernel)
theorem prep38_107 : Prepared 38 107 := Or.inl (by decide +kernel)
theorem prep38_108 : Prepared 38 108 := Or.inl (by decide +kernel)
theorem prep38_109 : Prepared 38 109 := Or.inl (by decide +kernel)
theorem prep38_110 : Prepared 38 110 := Or.inl (by decide +kernel)
theorem prep38_111 : Prepared 38 111 := Or.inl (by decide +kernel)

end Stage8Universal.D512
