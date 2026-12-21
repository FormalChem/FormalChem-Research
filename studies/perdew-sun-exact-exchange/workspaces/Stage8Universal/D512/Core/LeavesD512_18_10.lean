import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep18_160 : Prepared 18 160 := Or.inl (by decide +kernel)
theorem prep18_161 : Prepared 18 161 := Or.inl (by decide +kernel)
theorem prep18_162 : Prepared 18 162 := Or.inl (by decide +kernel)
def base18_163 : Nat := baseWord 18 163
theorem init18_163 : initialOK (boxAt 18 163) (cachedGrid 18 163) base18_163 = true ∧
    basicTree 18 163 base18_163 = true := by
  have h : (initialOK (boxAt 18 163) (cachedGrid 18 163) base18_163 &&
      basicTree 18 163 base18_163) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_163 : Prepared 18 163 := Or.inr ⟨base18_163,init18_163⟩
def base18_164 : Nat := baseWord 18 164
theorem init18_164 : initialOK (boxAt 18 164) (cachedGrid 18 164) base18_164 = true ∧
    basicTree 18 164 base18_164 = true := by
  have h : (initialOK (boxAt 18 164) (cachedGrid 18 164) base18_164 &&
      basicTree 18 164 base18_164) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_164 : Prepared 18 164 := Or.inr ⟨base18_164,init18_164⟩
def base18_165 : Nat := baseWord 18 165
theorem init18_165 : initialOK (boxAt 18 165) (cachedGrid 18 165) base18_165 = true ∧
    basicTree 18 165 base18_165 = true := by
  have h : (initialOK (boxAt 18 165) (cachedGrid 18 165) base18_165 &&
      basicTree 18 165 base18_165) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_165 : Prepared 18 165 := Or.inr ⟨base18_165,init18_165⟩
def base18_166 : Nat := baseWord 18 166
theorem init18_166 : initialOK (boxAt 18 166) (cachedGrid 18 166) base18_166 = true ∧
    basicTree 18 166 base18_166 = true := by
  have h : (initialOK (boxAt 18 166) (cachedGrid 18 166) base18_166 &&
      basicTree 18 166 base18_166) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_166 : Prepared 18 166 := Or.inr ⟨base18_166,init18_166⟩
def base18_167 : Nat := baseWord 18 167
theorem init18_167 : initialOK (boxAt 18 167) (cachedGrid 18 167) base18_167 = true ∧
    basicTree 18 167 base18_167 = true := by
  have h : (initialOK (boxAt 18 167) (cachedGrid 18 167) base18_167 &&
      basicTree 18 167 base18_167) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_167 : Prepared 18 167 := Or.inr ⟨base18_167,init18_167⟩
def base18_168 : Nat := baseWord 18 168
theorem init18_168 : initialOK (boxAt 18 168) (cachedGrid 18 168) base18_168 = true ∧
    basicTree 18 168 base18_168 = true := by
  have h : (initialOK (boxAt 18 168) (cachedGrid 18 168) base18_168 &&
      basicTree 18 168 base18_168) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_168 : Prepared 18 168 := Or.inr ⟨base18_168,init18_168⟩
def base18_169 : Nat := baseWord 18 169
theorem init18_169 : initialOK (boxAt 18 169) (cachedGrid 18 169) base18_169 = true ∧
    basicTree 18 169 base18_169 = true := by
  have h : (initialOK (boxAt 18 169) (cachedGrid 18 169) base18_169 &&
      basicTree 18 169 base18_169) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_169 : Prepared 18 169 := Or.inr ⟨base18_169,init18_169⟩
def base18_170 : Nat := baseWord 18 170
theorem init18_170 : initialOK (boxAt 18 170) (cachedGrid 18 170) base18_170 = true ∧
    basicTree 18 170 base18_170 = true := by
  have h : (initialOK (boxAt 18 170) (cachedGrid 18 170) base18_170 &&
      basicTree 18 170 base18_170) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_170 : Prepared 18 170 := Or.inr ⟨base18_170,init18_170⟩
def base18_171 : Nat := baseWord 18 171
theorem init18_171 : initialOK (boxAt 18 171) (cachedGrid 18 171) base18_171 = true ∧
    basicTree 18 171 base18_171 = true := by
  have h : (initialOK (boxAt 18 171) (cachedGrid 18 171) base18_171 &&
      basicTree 18 171 base18_171) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_171 : Prepared 18 171 := Or.inr ⟨base18_171,init18_171⟩
def base18_172 : Nat := baseWord 18 172
theorem init18_172 : initialOK (boxAt 18 172) (cachedGrid 18 172) base18_172 = true ∧
    basicTree 18 172 base18_172 = true := by
  have h : (initialOK (boxAt 18 172) (cachedGrid 18 172) base18_172 &&
      basicTree 18 172 base18_172) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_172 : Prepared 18 172 := Or.inr ⟨base18_172,init18_172⟩
def base18_173 : Nat := baseWord 18 173
theorem init18_173 : initialOK (boxAt 18 173) (cachedGrid 18 173) base18_173 = true ∧
    basicTree 18 173 base18_173 = true := by
  have h : (initialOK (boxAt 18 173) (cachedGrid 18 173) base18_173 &&
      basicTree 18 173 base18_173) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_173 : Prepared 18 173 := Or.inr ⟨base18_173,init18_173⟩
def base18_174 : Nat := baseWord 18 174
theorem init18_174 : initialOK (boxAt 18 174) (cachedGrid 18 174) base18_174 = true ∧
    basicTree 18 174 base18_174 = true := by
  have h : (initialOK (boxAt 18 174) (cachedGrid 18 174) base18_174 &&
      basicTree 18 174 base18_174) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_174 : Prepared 18 174 := Or.inr ⟨base18_174,init18_174⟩
def base18_175 : Nat := baseWord 18 175
theorem init18_175 : initialOK (boxAt 18 175) (cachedGrid 18 175) base18_175 = true ∧
    basicTree 18 175 base18_175 = true := by
  have h : (initialOK (boxAt 18 175) (cachedGrid 18 175) base18_175 &&
      basicTree 18 175 base18_175) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_175 : Prepared 18 175 := Or.inr ⟨base18_175,init18_175⟩

end Stage8Universal.D512
