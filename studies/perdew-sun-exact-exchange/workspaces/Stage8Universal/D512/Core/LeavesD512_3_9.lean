import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep3_144 : Prepared 3 144 := Or.inl (by decide +kernel)
theorem prep3_145 : Prepared 3 145 := Or.inl (by decide +kernel)
theorem prep3_146 : Prepared 3 146 := Or.inl (by decide +kernel)
theorem prep3_147 : Prepared 3 147 := Or.inl (by decide +kernel)
theorem prep3_148 : Prepared 3 148 := Or.inl (by decide +kernel)
theorem prep3_149 : Prepared 3 149 := Or.inl (by decide +kernel)
theorem prep3_150 : Prepared 3 150 := Or.inl (by decide +kernel)
theorem prep3_151 : Prepared 3 151 := Or.inl (by decide +kernel)
theorem prep3_152 : Prepared 3 152 := Or.inl (by decide +kernel)
theorem prep3_153 : Prepared 3 153 := Or.inl (by decide +kernel)
theorem prep3_154 : Prepared 3 154 := Or.inl (by decide +kernel)
theorem prep3_155 : Prepared 3 155 := Or.inl (by decide +kernel)
theorem prep3_156 : Prepared 3 156 := Or.inl (by decide +kernel)
theorem prep3_157 : Prepared 3 157 := Or.inl (by decide +kernel)
theorem prep3_158 : Prepared 3 158 := Or.inl (by decide +kernel)
def base3_159 : Nat := baseWord 3 159
theorem init3_159 : initialOK (boxAt 3 159) (cachedGrid 3 159) base3_159 = true ∧
    basicTree 3 159 base3_159 = true := by
  have h : (initialOK (boxAt 3 159) (cachedGrid 3 159) base3_159 &&
      basicTree 3 159 base3_159) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 159 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_159 : Prepared 3 159 := Or.inr ⟨base3_159,init3_159⟩

end Stage8Universal.D512
