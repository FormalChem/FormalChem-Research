import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep12_160 : Prepared 12 160 := Or.inl (by decide +kernel)
def base12_161 : Nat := baseWord 12 161
theorem init12_161 : initialOK (boxAt 12 161) (cachedGrid 12 161) base12_161 = true ∧
    basicTree 12 161 base12_161 = true := by
  have h : (initialOK (boxAt 12 161) (cachedGrid 12 161) base12_161 &&
      basicTree 12 161 base12_161) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_161 : Prepared 12 161 := Or.inr ⟨base12_161,init12_161⟩
def base12_162 : Nat := baseWord 12 162
theorem init12_162 : initialOK (boxAt 12 162) (cachedGrid 12 162) base12_162 = true ∧
    basicTree 12 162 base12_162 = true := by
  have h : (initialOK (boxAt 12 162) (cachedGrid 12 162) base12_162 &&
      basicTree 12 162 base12_162) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_162 : Prepared 12 162 := Or.inr ⟨base12_162,init12_162⟩
def base12_163 : Nat := baseWord 12 163
theorem init12_163 : initialOK (boxAt 12 163) (cachedGrid 12 163) base12_163 = true ∧
    basicTree 12 163 base12_163 = true := by
  have h : (initialOK (boxAt 12 163) (cachedGrid 12 163) base12_163 &&
      basicTree 12 163 base12_163) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_163 : Prepared 12 163 := Or.inr ⟨base12_163,init12_163⟩
def base12_164 : Nat := baseWord 12 164
theorem init12_164 : initialOK (boxAt 12 164) (cachedGrid 12 164) base12_164 = true ∧
    basicTree 12 164 base12_164 = true := by
  have h : (initialOK (boxAt 12 164) (cachedGrid 12 164) base12_164 &&
      basicTree 12 164 base12_164) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_164 : Prepared 12 164 := Or.inr ⟨base12_164,init12_164⟩
def base12_165 : Nat := baseWord 12 165
theorem init12_165 : initialOK (boxAt 12 165) (cachedGrid 12 165) base12_165 = true ∧
    basicTree 12 165 base12_165 = true := by
  have h : (initialOK (boxAt 12 165) (cachedGrid 12 165) base12_165 &&
      basicTree 12 165 base12_165) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_165 : Prepared 12 165 := Or.inr ⟨base12_165,init12_165⟩
def base12_166 : Nat := baseWord 12 166
theorem init12_166 : initialOK (boxAt 12 166) (cachedGrid 12 166) base12_166 = true ∧
    basicTree 12 166 base12_166 = true := by
  have h : (initialOK (boxAt 12 166) (cachedGrid 12 166) base12_166 &&
      basicTree 12 166 base12_166) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_166 : Prepared 12 166 := Or.inr ⟨base12_166,init12_166⟩
def base12_167 : Nat := baseWord 12 167
theorem init12_167 : initialOK (boxAt 12 167) (cachedGrid 12 167) base12_167 = true ∧
    basicTree 12 167 base12_167 = true := by
  have h : (initialOK (boxAt 12 167) (cachedGrid 12 167) base12_167 &&
      basicTree 12 167 base12_167) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_167 : Prepared 12 167 := Or.inr ⟨base12_167,init12_167⟩
def base12_168 : Nat := baseWord 12 168
theorem init12_168 : initialOK (boxAt 12 168) (cachedGrid 12 168) base12_168 = true ∧
    basicTree 12 168 base12_168 = true := by
  have h : (initialOK (boxAt 12 168) (cachedGrid 12 168) base12_168 &&
      basicTree 12 168 base12_168) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_168 : Prepared 12 168 := Or.inr ⟨base12_168,init12_168⟩
def base12_169 : Nat := baseWord 12 169
theorem init12_169 : initialOK (boxAt 12 169) (cachedGrid 12 169) base12_169 = true ∧
    basicTree 12 169 base12_169 = true := by
  have h : (initialOK (boxAt 12 169) (cachedGrid 12 169) base12_169 &&
      basicTree 12 169 base12_169) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_169 : Prepared 12 169 := Or.inr ⟨base12_169,init12_169⟩
def base12_170 : Nat := baseWord 12 170
theorem init12_170 : initialOK (boxAt 12 170) (cachedGrid 12 170) base12_170 = true ∧
    basicTree 12 170 base12_170 = true := by
  have h : (initialOK (boxAt 12 170) (cachedGrid 12 170) base12_170 &&
      basicTree 12 170 base12_170) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_170 : Prepared 12 170 := Or.inr ⟨base12_170,init12_170⟩
def base12_171 : Nat := baseWord 12 171
theorem init12_171 : initialOK (boxAt 12 171) (cachedGrid 12 171) base12_171 = true ∧
    basicTree 12 171 base12_171 = true := by
  have h : (initialOK (boxAt 12 171) (cachedGrid 12 171) base12_171 &&
      basicTree 12 171 base12_171) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_171 : Prepared 12 171 := Or.inr ⟨base12_171,init12_171⟩
def base12_172 : Nat := baseWord 12 172
theorem init12_172 : initialOK (boxAt 12 172) (cachedGrid 12 172) base12_172 = true ∧
    basicTree 12 172 base12_172 = true := by
  have h : (initialOK (boxAt 12 172) (cachedGrid 12 172) base12_172 &&
      basicTree 12 172 base12_172) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_172 : Prepared 12 172 := Or.inr ⟨base12_172,init12_172⟩
def base12_173 : Nat := baseWord 12 173
theorem init12_173 : initialOK (boxAt 12 173) (cachedGrid 12 173) base12_173 = true ∧
    basicTree 12 173 base12_173 = true := by
  have h : (initialOK (boxAt 12 173) (cachedGrid 12 173) base12_173 &&
      basicTree 12 173 base12_173) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_173 : Prepared 12 173 := Or.inr ⟨base12_173,init12_173⟩
def base12_174 : Nat := baseWord 12 174
theorem init12_174 : initialOK (boxAt 12 174) (cachedGrid 12 174) base12_174 = true ∧
    basicTree 12 174 base12_174 = true := by
  have h : (initialOK (boxAt 12 174) (cachedGrid 12 174) base12_174 &&
      basicTree 12 174 base12_174) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_174 : Prepared 12 174 := Or.inr ⟨base12_174,init12_174⟩
def base12_175 : Nat := baseWord 12 175
theorem init12_175 : initialOK (boxAt 12 175) (cachedGrid 12 175) base12_175 = true ∧
    basicTree 12 175 base12_175 = true := by
  have h : (initialOK (boxAt 12 175) (cachedGrid 12 175) base12_175 &&
      basicTree 12 175 base12_175) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_175 : Prepared 12 175 := Or.inr ⟨base12_175,init12_175⟩

end Stage8Universal.D512
