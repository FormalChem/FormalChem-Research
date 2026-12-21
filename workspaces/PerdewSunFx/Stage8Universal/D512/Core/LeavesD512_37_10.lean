import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep37_160 : Prepared 37 160 := Or.inl (by decide +kernel)
theorem prep37_161 : Prepared 37 161 := Or.inl (by decide +kernel)
theorem prep37_162 : Prepared 37 162 := Or.inl (by decide +kernel)
theorem prep37_163 : Prepared 37 163 := Or.inl (by decide +kernel)
theorem prep37_164 : Prepared 37 164 := Or.inl (by decide +kernel)
theorem prep37_165 : Prepared 37 165 := Or.inl (by decide +kernel)
theorem prep37_166 : Prepared 37 166 := Or.inl (by decide +kernel)
theorem prep37_167 : Prepared 37 167 := Or.inl (by decide +kernel)
theorem prep37_168 : Prepared 37 168 := Or.inl (by decide +kernel)
theorem prep37_169 : Prepared 37 169 := Or.inl (by decide +kernel)
theorem prep37_170 : Prepared 37 170 := Or.inl (by decide +kernel)
theorem prep37_171 : Prepared 37 171 := Or.inl (by decide +kernel)
theorem prep37_172 : Prepared 37 172 := Or.inl (by decide +kernel)
theorem prep37_173 : Prepared 37 173 := Or.inl (by decide +kernel)
theorem prep37_174 : Prepared 37 174 := Or.inl (by decide +kernel)
def base37_175 : Nat := baseWord 37 175
theorem init37_175 : initialOK (boxAt 37 175) (cachedGrid 37 175) base37_175 = true ∧
    basicTree 37 175 base37_175 = true := by
  have h : (initialOK (boxAt 37 175) (cachedGrid 37 175) base37_175 &&
      basicTree 37 175 base37_175) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_175 : Prepared 37 175 := Or.inr ⟨base37_175,init37_175⟩

end Stage8Universal.D512
