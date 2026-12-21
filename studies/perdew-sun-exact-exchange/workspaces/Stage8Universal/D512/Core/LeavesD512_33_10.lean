import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep33_160 : Prepared 33 160 := Or.inl (by decide +kernel)
theorem prep33_161 : Prepared 33 161 := Or.inl (by decide +kernel)
theorem prep33_162 : Prepared 33 162 := Or.inl (by decide +kernel)
theorem prep33_163 : Prepared 33 163 := Or.inl (by decide +kernel)
theorem prep33_164 : Prepared 33 164 := Or.inl (by decide +kernel)
theorem prep33_165 : Prepared 33 165 := Or.inl (by decide +kernel)
theorem prep33_166 : Prepared 33 166 := Or.inl (by decide +kernel)
theorem prep33_167 : Prepared 33 167 := Or.inl (by decide +kernel)
theorem prep33_168 : Prepared 33 168 := Or.inl (by decide +kernel)
theorem prep33_169 : Prepared 33 169 := Or.inl (by decide +kernel)
theorem prep33_170 : Prepared 33 170 := Or.inl (by decide +kernel)
theorem prep33_171 : Prepared 33 171 := Or.inl (by decide +kernel)
def base33_172 : Nat := baseWord 33 172
theorem init33_172 : initialOK (boxAt 33 172) (cachedGrid 33 172) base33_172 = true ∧
    basicTree 33 172 base33_172 = true := by
  have h : (initialOK (boxAt 33 172) (cachedGrid 33 172) base33_172 &&
      basicTree 33 172 base33_172) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_172 : Prepared 33 172 := Or.inr ⟨base33_172,init33_172⟩
def base33_173 : Nat := baseWord 33 173
theorem init33_173 : initialOK (boxAt 33 173) (cachedGrid 33 173) base33_173 = true ∧
    basicTree 33 173 base33_173 = true := by
  have h : (initialOK (boxAt 33 173) (cachedGrid 33 173) base33_173 &&
      basicTree 33 173 base33_173) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_173 : Prepared 33 173 := Or.inr ⟨base33_173,init33_173⟩
def base33_174 : Nat := baseWord 33 174
theorem init33_174 : initialOK (boxAt 33 174) (cachedGrid 33 174) base33_174 = true ∧
    basicTree 33 174 base33_174 = true := by
  have h : (initialOK (boxAt 33 174) (cachedGrid 33 174) base33_174 &&
      basicTree 33 174 base33_174) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_174 : Prepared 33 174 := Or.inr ⟨base33_174,init33_174⟩
def base33_175 : Nat := baseWord 33 175
theorem init33_175 : initialOK (boxAt 33 175) (cachedGrid 33 175) base33_175 = true ∧
    basicTree 33 175 base33_175 = true := by
  have h : (initialOK (boxAt 33 175) (cachedGrid 33 175) base33_175 &&
      basicTree 33 175 base33_175) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_175 : Prepared 33 175 := Or.inr ⟨base33_175,init33_175⟩

end Stage8Universal.D512
