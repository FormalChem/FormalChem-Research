import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep36_160 : Prepared 36 160 := Or.inl (by decide +kernel)
theorem prep36_161 : Prepared 36 161 := Or.inl (by decide +kernel)
theorem prep36_162 : Prepared 36 162 := Or.inl (by decide +kernel)
theorem prep36_163 : Prepared 36 163 := Or.inl (by decide +kernel)
theorem prep36_164 : Prepared 36 164 := Or.inl (by decide +kernel)
theorem prep36_165 : Prepared 36 165 := Or.inl (by decide +kernel)
theorem prep36_166 : Prepared 36 166 := Or.inl (by decide +kernel)
theorem prep36_167 : Prepared 36 167 := Or.inl (by decide +kernel)
theorem prep36_168 : Prepared 36 168 := Or.inl (by decide +kernel)
theorem prep36_169 : Prepared 36 169 := Or.inl (by decide +kernel)
theorem prep36_170 : Prepared 36 170 := Or.inl (by decide +kernel)
theorem prep36_171 : Prepared 36 171 := Or.inl (by decide +kernel)
theorem prep36_172 : Prepared 36 172 := Or.inl (by decide +kernel)
theorem prep36_173 : Prepared 36 173 := Or.inl (by decide +kernel)
def base36_174 : Nat := baseWord 36 174
theorem init36_174 : initialOK (boxAt 36 174) (cachedGrid 36 174) base36_174 = true ∧
    basicTree 36 174 base36_174 = true := by
  have h : (initialOK (boxAt 36 174) (cachedGrid 36 174) base36_174 &&
      basicTree 36 174 base36_174) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_174 : Prepared 36 174 := Or.inr ⟨base36_174,init36_174⟩
def base36_175 : Nat := baseWord 36 175
theorem init36_175 : initialOK (boxAt 36 175) (cachedGrid 36 175) base36_175 = true ∧
    basicTree 36 175 base36_175 = true := by
  have h : (initialOK (boxAt 36 175) (cachedGrid 36 175) base36_175 &&
      basicTree 36 175 base36_175) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_175 : Prepared 36 175 := Or.inr ⟨base36_175,init36_175⟩

end Stage8Universal.D512
