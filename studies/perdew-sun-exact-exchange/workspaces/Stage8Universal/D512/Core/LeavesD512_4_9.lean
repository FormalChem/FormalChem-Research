import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep4_144 : Prepared 4 144 := Or.inl (by decide +kernel)
theorem prep4_145 : Prepared 4 145 := Or.inl (by decide +kernel)
theorem prep4_146 : Prepared 4 146 := Or.inl (by decide +kernel)
theorem prep4_147 : Prepared 4 147 := Or.inl (by decide +kernel)
theorem prep4_148 : Prepared 4 148 := Or.inl (by decide +kernel)
theorem prep4_149 : Prepared 4 149 := Or.inl (by decide +kernel)
theorem prep4_150 : Prepared 4 150 := Or.inl (by decide +kernel)
theorem prep4_151 : Prepared 4 151 := Or.inl (by decide +kernel)
theorem prep4_152 : Prepared 4 152 := Or.inl (by decide +kernel)
theorem prep4_153 : Prepared 4 153 := Or.inl (by decide +kernel)
theorem prep4_154 : Prepared 4 154 := Or.inl (by decide +kernel)
theorem prep4_155 : Prepared 4 155 := Or.inl (by decide +kernel)
theorem prep4_156 : Prepared 4 156 := Or.inl (by decide +kernel)
theorem prep4_157 : Prepared 4 157 := Or.inl (by decide +kernel)
theorem prep4_158 : Prepared 4 158 := Or.inl (by decide +kernel)
def base4_159 : Nat := baseWord 4 159
theorem init4_159 : initialOK (boxAt 4 159) (cachedGrid 4 159) base4_159 = true ∧
    basicTree 4 159 base4_159 = true := by
  have h : (initialOK (boxAt 4 159) (cachedGrid 4 159) base4_159 &&
      basicTree 4 159 base4_159) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 159 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_159 : Prepared 4 159 := Or.inr ⟨base4_159,init4_159⟩

end Stage8Universal.D512
