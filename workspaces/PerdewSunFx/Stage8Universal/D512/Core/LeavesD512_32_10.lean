import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep32_160 : Prepared 32 160 := Or.inl (by decide +kernel)
theorem prep32_161 : Prepared 32 161 := Or.inl (by decide +kernel)
theorem prep32_162 : Prepared 32 162 := Or.inl (by decide +kernel)
theorem prep32_163 : Prepared 32 163 := Or.inl (by decide +kernel)
theorem prep32_164 : Prepared 32 164 := Or.inl (by decide +kernel)
theorem prep32_165 : Prepared 32 165 := Or.inl (by decide +kernel)
theorem prep32_166 : Prepared 32 166 := Or.inl (by decide +kernel)
theorem prep32_167 : Prepared 32 167 := Or.inl (by decide +kernel)
theorem prep32_168 : Prepared 32 168 := Or.inl (by decide +kernel)
theorem prep32_169 : Prepared 32 169 := Or.inl (by decide +kernel)
theorem prep32_170 : Prepared 32 170 := Or.inl (by decide +kernel)
def base32_171 : Nat := baseWord 32 171
theorem init32_171 : initialOK (boxAt 32 171) (cachedGrid 32 171) base32_171 = true ∧
    basicTree 32 171 base32_171 = true := by
  have h : (initialOK (boxAt 32 171) (cachedGrid 32 171) base32_171 &&
      basicTree 32 171 base32_171) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_171 : Prepared 32 171 := Or.inr ⟨base32_171,init32_171⟩
def base32_172 : Nat := baseWord 32 172
theorem init32_172 : initialOK (boxAt 32 172) (cachedGrid 32 172) base32_172 = true ∧
    basicTree 32 172 base32_172 = true := by
  have h : (initialOK (boxAt 32 172) (cachedGrid 32 172) base32_172 &&
      basicTree 32 172 base32_172) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_172 : Prepared 32 172 := Or.inr ⟨base32_172,init32_172⟩
def base32_173 : Nat := baseWord 32 173
theorem init32_173 : initialOK (boxAt 32 173) (cachedGrid 32 173) base32_173 = true ∧
    basicTree 32 173 base32_173 = true := by
  have h : (initialOK (boxAt 32 173) (cachedGrid 32 173) base32_173 &&
      basicTree 32 173 base32_173) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_173 : Prepared 32 173 := Or.inr ⟨base32_173,init32_173⟩
def base32_174 : Nat := baseWord 32 174
theorem init32_174 : initialOK (boxAt 32 174) (cachedGrid 32 174) base32_174 = true ∧
    basicTree 32 174 base32_174 = true := by
  have h : (initialOK (boxAt 32 174) (cachedGrid 32 174) base32_174 &&
      basicTree 32 174 base32_174) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_174 : Prepared 32 174 := Or.inr ⟨base32_174,init32_174⟩
def base32_175 : Nat := baseWord 32 175
theorem init32_175 : initialOK (boxAt 32 175) (cachedGrid 32 175) base32_175 = true ∧
    basicTree 32 175 base32_175 = true := by
  have h : (initialOK (boxAt 32 175) (cachedGrid 32 175) base32_175 &&
      basicTree 32 175 base32_175) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_175 : Prepared 32 175 := Or.inr ⟨base32_175,init32_175⟩

end Stage8Universal.D512
