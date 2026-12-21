import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep20_160 : Prepared 20 160 := Or.inl (by decide +kernel)
theorem prep20_161 : Prepared 20 161 := Or.inl (by decide +kernel)
theorem prep20_162 : Prepared 20 162 := Or.inl (by decide +kernel)
def base20_163 : Nat := baseWord 20 163
theorem init20_163 : initialOK (boxAt 20 163) (cachedGrid 20 163) base20_163 = true ∧
    basicTree 20 163 base20_163 = true := by
  have h : (initialOK (boxAt 20 163) (cachedGrid 20 163) base20_163 &&
      basicTree 20 163 base20_163) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_163 : Prepared 20 163 := Or.inr ⟨base20_163,init20_163⟩
def base20_164 : Nat := baseWord 20 164
theorem init20_164 : initialOK (boxAt 20 164) (cachedGrid 20 164) base20_164 = true ∧
    basicTree 20 164 base20_164 = true := by
  have h : (initialOK (boxAt 20 164) (cachedGrid 20 164) base20_164 &&
      basicTree 20 164 base20_164) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_164 : Prepared 20 164 := Or.inr ⟨base20_164,init20_164⟩
def base20_165 : Nat := baseWord 20 165
theorem init20_165 : initialOK (boxAt 20 165) (cachedGrid 20 165) base20_165 = true ∧
    basicTree 20 165 base20_165 = true := by
  have h : (initialOK (boxAt 20 165) (cachedGrid 20 165) base20_165 &&
      basicTree 20 165 base20_165) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_165 : Prepared 20 165 := Or.inr ⟨base20_165,init20_165⟩
def base20_166 : Nat := baseWord 20 166
theorem init20_166 : initialOK (boxAt 20 166) (cachedGrid 20 166) base20_166 = true ∧
    basicTree 20 166 base20_166 = true := by
  have h : (initialOK (boxAt 20 166) (cachedGrid 20 166) base20_166 &&
      basicTree 20 166 base20_166) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_166 : Prepared 20 166 := Or.inr ⟨base20_166,init20_166⟩
def base20_167 : Nat := baseWord 20 167
theorem init20_167 : initialOK (boxAt 20 167) (cachedGrid 20 167) base20_167 = true ∧
    basicTree 20 167 base20_167 = true := by
  have h : (initialOK (boxAt 20 167) (cachedGrid 20 167) base20_167 &&
      basicTree 20 167 base20_167) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_167 : Prepared 20 167 := Or.inr ⟨base20_167,init20_167⟩
def base20_168 : Nat := baseWord 20 168
theorem init20_168 : initialOK (boxAt 20 168) (cachedGrid 20 168) base20_168 = true ∧
    basicTree 20 168 base20_168 = true := by
  have h : (initialOK (boxAt 20 168) (cachedGrid 20 168) base20_168 &&
      basicTree 20 168 base20_168) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_168 : Prepared 20 168 := Or.inr ⟨base20_168,init20_168⟩
def base20_169 : Nat := baseWord 20 169
theorem init20_169 : initialOK (boxAt 20 169) (cachedGrid 20 169) base20_169 = true ∧
    basicTree 20 169 base20_169 = true := by
  have h : (initialOK (boxAt 20 169) (cachedGrid 20 169) base20_169 &&
      basicTree 20 169 base20_169) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_169 : Prepared 20 169 := Or.inr ⟨base20_169,init20_169⟩
def base20_170 : Nat := baseWord 20 170
theorem init20_170 : initialOK (boxAt 20 170) (cachedGrid 20 170) base20_170 = true ∧
    basicTree 20 170 base20_170 = true := by
  have h : (initialOK (boxAt 20 170) (cachedGrid 20 170) base20_170 &&
      basicTree 20 170 base20_170) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_170 : Prepared 20 170 := Or.inr ⟨base20_170,init20_170⟩
def base20_171 : Nat := baseWord 20 171
theorem init20_171 : initialOK (boxAt 20 171) (cachedGrid 20 171) base20_171 = true ∧
    basicTree 20 171 base20_171 = true := by
  have h : (initialOK (boxAt 20 171) (cachedGrid 20 171) base20_171 &&
      basicTree 20 171 base20_171) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_171 : Prepared 20 171 := Or.inr ⟨base20_171,init20_171⟩
def base20_172 : Nat := baseWord 20 172
theorem init20_172 : initialOK (boxAt 20 172) (cachedGrid 20 172) base20_172 = true ∧
    basicTree 20 172 base20_172 = true := by
  have h : (initialOK (boxAt 20 172) (cachedGrid 20 172) base20_172 &&
      basicTree 20 172 base20_172) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_172 : Prepared 20 172 := Or.inr ⟨base20_172,init20_172⟩
def base20_173 : Nat := baseWord 20 173
theorem init20_173 : initialOK (boxAt 20 173) (cachedGrid 20 173) base20_173 = true ∧
    basicTree 20 173 base20_173 = true := by
  have h : (initialOK (boxAt 20 173) (cachedGrid 20 173) base20_173 &&
      basicTree 20 173 base20_173) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_173 : Prepared 20 173 := Or.inr ⟨base20_173,init20_173⟩
def base20_174 : Nat := baseWord 20 174
theorem init20_174 : initialOK (boxAt 20 174) (cachedGrid 20 174) base20_174 = true ∧
    basicTree 20 174 base20_174 = true := by
  have h : (initialOK (boxAt 20 174) (cachedGrid 20 174) base20_174 &&
      basicTree 20 174 base20_174) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_174 : Prepared 20 174 := Or.inr ⟨base20_174,init20_174⟩
def base20_175 : Nat := baseWord 20 175
theorem init20_175 : initialOK (boxAt 20 175) (cachedGrid 20 175) base20_175 = true ∧
    basicTree 20 175 base20_175 = true := by
  have h : (initialOK (boxAt 20 175) (cachedGrid 20 175) base20_175 &&
      basicTree 20 175 base20_175) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_175 : Prepared 20 175 := Or.inr ⟨base20_175,init20_175⟩

end Stage8Universal.D512
