import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep2_144 : Prepared 2 144 := Or.inl (by decide +kernel)
theorem prep2_145 : Prepared 2 145 := Or.inl (by decide +kernel)
theorem prep2_146 : Prepared 2 146 := Or.inl (by decide +kernel)
theorem prep2_147 : Prepared 2 147 := Or.inl (by decide +kernel)
theorem prep2_148 : Prepared 2 148 := Or.inl (by decide +kernel)
theorem prep2_149 : Prepared 2 149 := Or.inl (by decide +kernel)
theorem prep2_150 : Prepared 2 150 := Or.inl (by decide +kernel)
theorem prep2_151 : Prepared 2 151 := Or.inl (by decide +kernel)
theorem prep2_152 : Prepared 2 152 := Or.inl (by decide +kernel)
theorem prep2_153 : Prepared 2 153 := Or.inl (by decide +kernel)
theorem prep2_154 : Prepared 2 154 := Or.inl (by decide +kernel)
theorem prep2_155 : Prepared 2 155 := Or.inl (by decide +kernel)
theorem prep2_156 : Prepared 2 156 := Or.inl (by decide +kernel)
theorem prep2_157 : Prepared 2 157 := Or.inl (by decide +kernel)
theorem prep2_158 : Prepared 2 158 := Or.inl (by decide +kernel)
def base2_159 : Nat := baseWord 2 159
theorem init2_159 : initialOK (boxAt 2 159) (cachedGrid 2 159) base2_159 = true ∧
    basicTree 2 159 base2_159 = true := by
  have h : (initialOK (boxAt 2 159) (cachedGrid 2 159) base2_159 &&
      basicTree 2 159 base2_159) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 159 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_159 : Prepared 2 159 := Or.inr ⟨base2_159,init2_159⟩

end Stage8Universal.D512
