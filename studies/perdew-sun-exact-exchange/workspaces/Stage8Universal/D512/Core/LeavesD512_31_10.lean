import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep31_160 : Prepared 31 160 := Or.inl (by decide +kernel)
theorem prep31_161 : Prepared 31 161 := Or.inl (by decide +kernel)
theorem prep31_162 : Prepared 31 162 := Or.inl (by decide +kernel)
theorem prep31_163 : Prepared 31 163 := Or.inl (by decide +kernel)
theorem prep31_164 : Prepared 31 164 := Or.inl (by decide +kernel)
theorem prep31_165 : Prepared 31 165 := Or.inl (by decide +kernel)
theorem prep31_166 : Prepared 31 166 := Or.inl (by decide +kernel)
theorem prep31_167 : Prepared 31 167 := Or.inl (by decide +kernel)
theorem prep31_168 : Prepared 31 168 := Or.inl (by decide +kernel)
theorem prep31_169 : Prepared 31 169 := Or.inl (by decide +kernel)
def base31_170 : Nat := baseWord 31 170
theorem init31_170 : initialOK (boxAt 31 170) (cachedGrid 31 170) base31_170 = true ∧
    basicTree 31 170 base31_170 = true := by
  have h : (initialOK (boxAt 31 170) (cachedGrid 31 170) base31_170 &&
      basicTree 31 170 base31_170) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_170 : Prepared 31 170 := Or.inr ⟨base31_170,init31_170⟩
def base31_171 : Nat := baseWord 31 171
theorem init31_171 : initialOK (boxAt 31 171) (cachedGrid 31 171) base31_171 = true ∧
    basicTree 31 171 base31_171 = true := by
  have h : (initialOK (boxAt 31 171) (cachedGrid 31 171) base31_171 &&
      basicTree 31 171 base31_171) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_171 : Prepared 31 171 := Or.inr ⟨base31_171,init31_171⟩
def base31_172 : Nat := baseWord 31 172
theorem init31_172 : initialOK (boxAt 31 172) (cachedGrid 31 172) base31_172 = true ∧
    basicTree 31 172 base31_172 = true := by
  have h : (initialOK (boxAt 31 172) (cachedGrid 31 172) base31_172 &&
      basicTree 31 172 base31_172) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_172 : Prepared 31 172 := Or.inr ⟨base31_172,init31_172⟩
def base31_173 : Nat := baseWord 31 173
theorem init31_173 : initialOK (boxAt 31 173) (cachedGrid 31 173) base31_173 = true ∧
    basicTree 31 173 base31_173 = true := by
  have h : (initialOK (boxAt 31 173) (cachedGrid 31 173) base31_173 &&
      basicTree 31 173 base31_173) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_173 : Prepared 31 173 := Or.inr ⟨base31_173,init31_173⟩
def base31_174 : Nat := baseWord 31 174
theorem init31_174 : initialOK (boxAt 31 174) (cachedGrid 31 174) base31_174 = true ∧
    basicTree 31 174 base31_174 = true := by
  have h : (initialOK (boxAt 31 174) (cachedGrid 31 174) base31_174 &&
      basicTree 31 174 base31_174) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_174 : Prepared 31 174 := Or.inr ⟨base31_174,init31_174⟩
def base31_175 : Nat := baseWord 31 175
theorem init31_175 : initialOK (boxAt 31 175) (cachedGrid 31 175) base31_175 = true ∧
    basicTree 31 175 base31_175 = true := by
  have h : (initialOK (boxAt 31 175) (cachedGrid 31 175) base31_175 &&
      basicTree 31 175 base31_175) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_175 : Prepared 31 175 := Or.inr ⟨base31_175,init31_175⟩

end Stage8Universal.D512
