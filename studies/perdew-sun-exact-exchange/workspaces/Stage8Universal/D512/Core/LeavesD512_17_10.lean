import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep17_160 : Prepared 17 160 := Or.inl (by decide +kernel)
theorem prep17_161 : Prepared 17 161 := Or.inl (by decide +kernel)
def base17_162 : Nat := baseWord 17 162
theorem init17_162 : initialOK (boxAt 17 162) (cachedGrid 17 162) base17_162 = true ∧
    basicTree 17 162 base17_162 = true := by
  have h : (initialOK (boxAt 17 162) (cachedGrid 17 162) base17_162 &&
      basicTree 17 162 base17_162) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_162 : Prepared 17 162 := Or.inr ⟨base17_162,init17_162⟩
def base17_163 : Nat := baseWord 17 163
theorem init17_163 : initialOK (boxAt 17 163) (cachedGrid 17 163) base17_163 = true ∧
    basicTree 17 163 base17_163 = true := by
  have h : (initialOK (boxAt 17 163) (cachedGrid 17 163) base17_163 &&
      basicTree 17 163 base17_163) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_163 : Prepared 17 163 := Or.inr ⟨base17_163,init17_163⟩
def base17_164 : Nat := baseWord 17 164
theorem init17_164 : initialOK (boxAt 17 164) (cachedGrid 17 164) base17_164 = true ∧
    basicTree 17 164 base17_164 = true := by
  have h : (initialOK (boxAt 17 164) (cachedGrid 17 164) base17_164 &&
      basicTree 17 164 base17_164) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_164 : Prepared 17 164 := Or.inr ⟨base17_164,init17_164⟩
def base17_165 : Nat := baseWord 17 165
theorem init17_165 : initialOK (boxAt 17 165) (cachedGrid 17 165) base17_165 = true ∧
    basicTree 17 165 base17_165 = true := by
  have h : (initialOK (boxAt 17 165) (cachedGrid 17 165) base17_165 &&
      basicTree 17 165 base17_165) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_165 : Prepared 17 165 := Or.inr ⟨base17_165,init17_165⟩
def base17_166 : Nat := baseWord 17 166
theorem init17_166 : initialOK (boxAt 17 166) (cachedGrid 17 166) base17_166 = true ∧
    basicTree 17 166 base17_166 = true := by
  have h : (initialOK (boxAt 17 166) (cachedGrid 17 166) base17_166 &&
      basicTree 17 166 base17_166) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_166 : Prepared 17 166 := Or.inr ⟨base17_166,init17_166⟩
def base17_167 : Nat := baseWord 17 167
theorem init17_167 : initialOK (boxAt 17 167) (cachedGrid 17 167) base17_167 = true ∧
    basicTree 17 167 base17_167 = true := by
  have h : (initialOK (boxAt 17 167) (cachedGrid 17 167) base17_167 &&
      basicTree 17 167 base17_167) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_167 : Prepared 17 167 := Or.inr ⟨base17_167,init17_167⟩
def base17_168 : Nat := baseWord 17 168
theorem init17_168 : initialOK (boxAt 17 168) (cachedGrid 17 168) base17_168 = true ∧
    basicTree 17 168 base17_168 = true := by
  have h : (initialOK (boxAt 17 168) (cachedGrid 17 168) base17_168 &&
      basicTree 17 168 base17_168) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_168 : Prepared 17 168 := Or.inr ⟨base17_168,init17_168⟩
def base17_169 : Nat := baseWord 17 169
theorem init17_169 : initialOK (boxAt 17 169) (cachedGrid 17 169) base17_169 = true ∧
    basicTree 17 169 base17_169 = true := by
  have h : (initialOK (boxAt 17 169) (cachedGrid 17 169) base17_169 &&
      basicTree 17 169 base17_169) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_169 : Prepared 17 169 := Or.inr ⟨base17_169,init17_169⟩
def base17_170 : Nat := baseWord 17 170
theorem init17_170 : initialOK (boxAt 17 170) (cachedGrid 17 170) base17_170 = true ∧
    basicTree 17 170 base17_170 = true := by
  have h : (initialOK (boxAt 17 170) (cachedGrid 17 170) base17_170 &&
      basicTree 17 170 base17_170) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_170 : Prepared 17 170 := Or.inr ⟨base17_170,init17_170⟩
def base17_171 : Nat := baseWord 17 171
theorem init17_171 : initialOK (boxAt 17 171) (cachedGrid 17 171) base17_171 = true ∧
    basicTree 17 171 base17_171 = true := by
  have h : (initialOK (boxAt 17 171) (cachedGrid 17 171) base17_171 &&
      basicTree 17 171 base17_171) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_171 : Prepared 17 171 := Or.inr ⟨base17_171,init17_171⟩
def base17_172 : Nat := baseWord 17 172
theorem init17_172 : initialOK (boxAt 17 172) (cachedGrid 17 172) base17_172 = true ∧
    basicTree 17 172 base17_172 = true := by
  have h : (initialOK (boxAt 17 172) (cachedGrid 17 172) base17_172 &&
      basicTree 17 172 base17_172) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_172 : Prepared 17 172 := Or.inr ⟨base17_172,init17_172⟩
def base17_173 : Nat := baseWord 17 173
theorem init17_173 : initialOK (boxAt 17 173) (cachedGrid 17 173) base17_173 = true ∧
    basicTree 17 173 base17_173 = true := by
  have h : (initialOK (boxAt 17 173) (cachedGrid 17 173) base17_173 &&
      basicTree 17 173 base17_173) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_173 : Prepared 17 173 := Or.inr ⟨base17_173,init17_173⟩
def base17_174 : Nat := baseWord 17 174
theorem init17_174 : initialOK (boxAt 17 174) (cachedGrid 17 174) base17_174 = true ∧
    basicTree 17 174 base17_174 = true := by
  have h : (initialOK (boxAt 17 174) (cachedGrid 17 174) base17_174 &&
      basicTree 17 174 base17_174) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_174 : Prepared 17 174 := Or.inr ⟨base17_174,init17_174⟩
def base17_175 : Nat := baseWord 17 175
theorem init17_175 : initialOK (boxAt 17 175) (cachedGrid 17 175) base17_175 = true ∧
    basicTree 17 175 base17_175 = true := by
  have h : (initialOK (boxAt 17 175) (cachedGrid 17 175) base17_175 &&
      basicTree 17 175 base17_175) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_175 : Prepared 17 175 := Or.inr ⟨base17_175,init17_175⟩

end Stage8Universal.D512
