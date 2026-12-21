import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep0_144 : Prepared 0 144 := Or.inl (by decide +kernel)
theorem prep0_145 : Prepared 0 145 := Or.inl (by decide +kernel)
theorem prep0_146 : Prepared 0 146 := Or.inl (by decide +kernel)
theorem prep0_147 : Prepared 0 147 := Or.inl (by decide +kernel)
theorem prep0_148 : Prepared 0 148 := Or.inl (by decide +kernel)
theorem prep0_149 : Prepared 0 149 := Or.inl (by decide +kernel)
theorem prep0_150 : Prepared 0 150 := Or.inl (by decide +kernel)
theorem prep0_151 : Prepared 0 151 := Or.inl (by decide +kernel)
theorem prep0_152 : Prepared 0 152 := Or.inl (by decide +kernel)
theorem prep0_153 : Prepared 0 153 := Or.inl (by decide +kernel)
theorem prep0_154 : Prepared 0 154 := Or.inl (by decide +kernel)
theorem prep0_155 : Prepared 0 155 := Or.inl (by decide +kernel)
theorem prep0_156 : Prepared 0 156 := Or.inl (by decide +kernel)
theorem prep0_157 : Prepared 0 157 := Or.inl (by decide +kernel)
theorem prep0_158 : Prepared 0 158 := Or.inl (by decide +kernel)
def base0_159 : Nat := baseWord 0 159
theorem init0_159 : initialOK (boxAt 0 159) (cachedGrid 0 159) base0_159 = true ∧
    basicTree 0 159 base0_159 = true := by
  have h : (initialOK (boxAt 0 159) (cachedGrid 0 159) base0_159 &&
      basicTree 0 159 base0_159) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 159 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_159 : Prepared 0 159 := Or.inr ⟨base0_159,init0_159⟩

end Stage8Universal.D512
