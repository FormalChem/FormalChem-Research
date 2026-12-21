import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep1_144 : Prepared 1 144 := Or.inl (by decide +kernel)
theorem prep1_145 : Prepared 1 145 := Or.inl (by decide +kernel)
theorem prep1_146 : Prepared 1 146 := Or.inl (by decide +kernel)
theorem prep1_147 : Prepared 1 147 := Or.inl (by decide +kernel)
theorem prep1_148 : Prepared 1 148 := Or.inl (by decide +kernel)
theorem prep1_149 : Prepared 1 149 := Or.inl (by decide +kernel)
theorem prep1_150 : Prepared 1 150 := Or.inl (by decide +kernel)
theorem prep1_151 : Prepared 1 151 := Or.inl (by decide +kernel)
theorem prep1_152 : Prepared 1 152 := Or.inl (by decide +kernel)
theorem prep1_153 : Prepared 1 153 := Or.inl (by decide +kernel)
theorem prep1_154 : Prepared 1 154 := Or.inl (by decide +kernel)
theorem prep1_155 : Prepared 1 155 := Or.inl (by decide +kernel)
theorem prep1_156 : Prepared 1 156 := Or.inl (by decide +kernel)
theorem prep1_157 : Prepared 1 157 := Or.inl (by decide +kernel)
theorem prep1_158 : Prepared 1 158 := Or.inl (by decide +kernel)
def base1_159 : Nat := baseWord 1 159
theorem init1_159 : initialOK (boxAt 1 159) (cachedGrid 1 159) base1_159 = true ∧
    basicTree 1 159 base1_159 = true := by
  have h : (initialOK (boxAt 1 159) (cachedGrid 1 159) base1_159 &&
      basicTree 1 159 base1_159) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 159 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_159 : Prepared 1 159 := Or.inr ⟨base1_159,init1_159⟩

end Stage8Universal.D512
