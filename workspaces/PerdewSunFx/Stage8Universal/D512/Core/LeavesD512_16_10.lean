import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep16_160 : Prepared 16 160 := Or.inl (by decide +kernel)
theorem prep16_161 : Prepared 16 161 := Or.inl (by decide +kernel)
def base16_162 : Nat := baseWord 16 162
theorem init16_162 : initialOK (boxAt 16 162) (cachedGrid 16 162) base16_162 = true ∧
    basicTree 16 162 base16_162 = true := by
  have h : (initialOK (boxAt 16 162) (cachedGrid 16 162) base16_162 &&
      basicTree 16 162 base16_162) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_162 : Prepared 16 162 := Or.inr ⟨base16_162,init16_162⟩
def base16_163 : Nat := baseWord 16 163
theorem init16_163 : initialOK (boxAt 16 163) (cachedGrid 16 163) base16_163 = true ∧
    basicTree 16 163 base16_163 = true := by
  have h : (initialOK (boxAt 16 163) (cachedGrid 16 163) base16_163 &&
      basicTree 16 163 base16_163) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_163 : Prepared 16 163 := Or.inr ⟨base16_163,init16_163⟩
def base16_164 : Nat := baseWord 16 164
theorem init16_164 : initialOK (boxAt 16 164) (cachedGrid 16 164) base16_164 = true ∧
    basicTree 16 164 base16_164 = true := by
  have h : (initialOK (boxAt 16 164) (cachedGrid 16 164) base16_164 &&
      basicTree 16 164 base16_164) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_164 : Prepared 16 164 := Or.inr ⟨base16_164,init16_164⟩
def base16_165 : Nat := baseWord 16 165
theorem init16_165 : initialOK (boxAt 16 165) (cachedGrid 16 165) base16_165 = true ∧
    basicTree 16 165 base16_165 = true := by
  have h : (initialOK (boxAt 16 165) (cachedGrid 16 165) base16_165 &&
      basicTree 16 165 base16_165) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_165 : Prepared 16 165 := Or.inr ⟨base16_165,init16_165⟩
def base16_166 : Nat := baseWord 16 166
theorem init16_166 : initialOK (boxAt 16 166) (cachedGrid 16 166) base16_166 = true ∧
    basicTree 16 166 base16_166 = true := by
  have h : (initialOK (boxAt 16 166) (cachedGrid 16 166) base16_166 &&
      basicTree 16 166 base16_166) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_166 : Prepared 16 166 := Or.inr ⟨base16_166,init16_166⟩
def base16_167 : Nat := baseWord 16 167
theorem init16_167 : initialOK (boxAt 16 167) (cachedGrid 16 167) base16_167 = true ∧
    basicTree 16 167 base16_167 = true := by
  have h : (initialOK (boxAt 16 167) (cachedGrid 16 167) base16_167 &&
      basicTree 16 167 base16_167) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_167 : Prepared 16 167 := Or.inr ⟨base16_167,init16_167⟩
def base16_168 : Nat := baseWord 16 168
theorem init16_168 : initialOK (boxAt 16 168) (cachedGrid 16 168) base16_168 = true ∧
    basicTree 16 168 base16_168 = true := by
  have h : (initialOK (boxAt 16 168) (cachedGrid 16 168) base16_168 &&
      basicTree 16 168 base16_168) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_168 : Prepared 16 168 := Or.inr ⟨base16_168,init16_168⟩
def base16_169 : Nat := baseWord 16 169
theorem init16_169 : initialOK (boxAt 16 169) (cachedGrid 16 169) base16_169 = true ∧
    basicTree 16 169 base16_169 = true := by
  have h : (initialOK (boxAt 16 169) (cachedGrid 16 169) base16_169 &&
      basicTree 16 169 base16_169) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_169 : Prepared 16 169 := Or.inr ⟨base16_169,init16_169⟩
def base16_170 : Nat := baseWord 16 170
theorem init16_170 : initialOK (boxAt 16 170) (cachedGrid 16 170) base16_170 = true ∧
    basicTree 16 170 base16_170 = true := by
  have h : (initialOK (boxAt 16 170) (cachedGrid 16 170) base16_170 &&
      basicTree 16 170 base16_170) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_170 : Prepared 16 170 := Or.inr ⟨base16_170,init16_170⟩
def base16_171 : Nat := baseWord 16 171
theorem init16_171 : initialOK (boxAt 16 171) (cachedGrid 16 171) base16_171 = true ∧
    basicTree 16 171 base16_171 = true := by
  have h : (initialOK (boxAt 16 171) (cachedGrid 16 171) base16_171 &&
      basicTree 16 171 base16_171) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_171 : Prepared 16 171 := Or.inr ⟨base16_171,init16_171⟩
def base16_172 : Nat := baseWord 16 172
theorem init16_172 : initialOK (boxAt 16 172) (cachedGrid 16 172) base16_172 = true ∧
    basicTree 16 172 base16_172 = true := by
  have h : (initialOK (boxAt 16 172) (cachedGrid 16 172) base16_172 &&
      basicTree 16 172 base16_172) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_172 : Prepared 16 172 := Or.inr ⟨base16_172,init16_172⟩
def base16_173 : Nat := baseWord 16 173
theorem init16_173 : initialOK (boxAt 16 173) (cachedGrid 16 173) base16_173 = true ∧
    basicTree 16 173 base16_173 = true := by
  have h : (initialOK (boxAt 16 173) (cachedGrid 16 173) base16_173 &&
      basicTree 16 173 base16_173) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_173 : Prepared 16 173 := Or.inr ⟨base16_173,init16_173⟩
def base16_174 : Nat := baseWord 16 174
theorem init16_174 : initialOK (boxAt 16 174) (cachedGrid 16 174) base16_174 = true ∧
    basicTree 16 174 base16_174 = true := by
  have h : (initialOK (boxAt 16 174) (cachedGrid 16 174) base16_174 &&
      basicTree 16 174 base16_174) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_174 : Prepared 16 174 := Or.inr ⟨base16_174,init16_174⟩
def base16_175 : Nat := baseWord 16 175
theorem init16_175 : initialOK (boxAt 16 175) (cachedGrid 16 175) base16_175 = true ∧
    basicTree 16 175 base16_175 = true := by
  have h : (initialOK (boxAt 16 175) (cachedGrid 16 175) base16_175 &&
      basicTree 16 175 base16_175) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_175 : Prepared 16 175 := Or.inr ⟨base16_175,init16_175⟩

end Stage8Universal.D512
