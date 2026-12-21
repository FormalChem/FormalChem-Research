import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep24_160 : Prepared 24 160 := Or.inl (by decide +kernel)
theorem prep24_161 : Prepared 24 161 := Or.inl (by decide +kernel)
theorem prep24_162 : Prepared 24 162 := Or.inl (by decide +kernel)
theorem prep24_163 : Prepared 24 163 := Or.inl (by decide +kernel)
theorem prep24_164 : Prepared 24 164 := Or.inl (by decide +kernel)
def base24_165 : Nat := baseWord 24 165
theorem init24_165 : initialOK (boxAt 24 165) (cachedGrid 24 165) base24_165 = true ∧
    basicTree 24 165 base24_165 = true := by
  have h : (initialOK (boxAt 24 165) (cachedGrid 24 165) base24_165 &&
      basicTree 24 165 base24_165) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_165 : Prepared 24 165 := Or.inr ⟨base24_165,init24_165⟩
def base24_166 : Nat := baseWord 24 166
theorem init24_166 : initialOK (boxAt 24 166) (cachedGrid 24 166) base24_166 = true ∧
    basicTree 24 166 base24_166 = true := by
  have h : (initialOK (boxAt 24 166) (cachedGrid 24 166) base24_166 &&
      basicTree 24 166 base24_166) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_166 : Prepared 24 166 := Or.inr ⟨base24_166,init24_166⟩
def base24_167 : Nat := baseWord 24 167
theorem init24_167 : initialOK (boxAt 24 167) (cachedGrid 24 167) base24_167 = true ∧
    basicTree 24 167 base24_167 = true := by
  have h : (initialOK (boxAt 24 167) (cachedGrid 24 167) base24_167 &&
      basicTree 24 167 base24_167) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_167 : Prepared 24 167 := Or.inr ⟨base24_167,init24_167⟩
def base24_168 : Nat := baseWord 24 168
theorem init24_168 : initialOK (boxAt 24 168) (cachedGrid 24 168) base24_168 = true ∧
    basicTree 24 168 base24_168 = true := by
  have h : (initialOK (boxAt 24 168) (cachedGrid 24 168) base24_168 &&
      basicTree 24 168 base24_168) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_168 : Prepared 24 168 := Or.inr ⟨base24_168,init24_168⟩
def base24_169 : Nat := baseWord 24 169
theorem init24_169 : initialOK (boxAt 24 169) (cachedGrid 24 169) base24_169 = true ∧
    basicTree 24 169 base24_169 = true := by
  have h : (initialOK (boxAt 24 169) (cachedGrid 24 169) base24_169 &&
      basicTree 24 169 base24_169) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_169 : Prepared 24 169 := Or.inr ⟨base24_169,init24_169⟩
def base24_170 : Nat := baseWord 24 170
theorem init24_170 : initialOK (boxAt 24 170) (cachedGrid 24 170) base24_170 = true ∧
    basicTree 24 170 base24_170 = true := by
  have h : (initialOK (boxAt 24 170) (cachedGrid 24 170) base24_170 &&
      basicTree 24 170 base24_170) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_170 : Prepared 24 170 := Or.inr ⟨base24_170,init24_170⟩
def base24_171 : Nat := baseWord 24 171
theorem init24_171 : initialOK (boxAt 24 171) (cachedGrid 24 171) base24_171 = true ∧
    basicTree 24 171 base24_171 = true := by
  have h : (initialOK (boxAt 24 171) (cachedGrid 24 171) base24_171 &&
      basicTree 24 171 base24_171) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_171 : Prepared 24 171 := Or.inr ⟨base24_171,init24_171⟩
def base24_172 : Nat := baseWord 24 172
theorem init24_172 : initialOK (boxAt 24 172) (cachedGrid 24 172) base24_172 = true ∧
    basicTree 24 172 base24_172 = true := by
  have h : (initialOK (boxAt 24 172) (cachedGrid 24 172) base24_172 &&
      basicTree 24 172 base24_172) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_172 : Prepared 24 172 := Or.inr ⟨base24_172,init24_172⟩
def base24_173 : Nat := baseWord 24 173
theorem init24_173 : initialOK (boxAt 24 173) (cachedGrid 24 173) base24_173 = true ∧
    basicTree 24 173 base24_173 = true := by
  have h : (initialOK (boxAt 24 173) (cachedGrid 24 173) base24_173 &&
      basicTree 24 173 base24_173) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_173 : Prepared 24 173 := Or.inr ⟨base24_173,init24_173⟩
def base24_174 : Nat := baseWord 24 174
theorem init24_174 : initialOK (boxAt 24 174) (cachedGrid 24 174) base24_174 = true ∧
    basicTree 24 174 base24_174 = true := by
  have h : (initialOK (boxAt 24 174) (cachedGrid 24 174) base24_174 &&
      basicTree 24 174 base24_174) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_174 : Prepared 24 174 := Or.inr ⟨base24_174,init24_174⟩
def base24_175 : Nat := baseWord 24 175
theorem init24_175 : initialOK (boxAt 24 175) (cachedGrid 24 175) base24_175 = true ∧
    basicTree 24 175 base24_175 = true := by
  have h : (initialOK (boxAt 24 175) (cachedGrid 24 175) base24_175 &&
      basicTree 24 175 base24_175) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_175 : Prepared 24 175 := Or.inr ⟨base24_175,init24_175⟩

end Stage8Universal.D512
