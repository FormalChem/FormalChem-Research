import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep13_160 : Prepared 13 160 := Or.inl (by decide +kernel)
def base13_161 : Nat := baseWord 13 161
theorem init13_161 : initialOK (boxAt 13 161) (cachedGrid 13 161) base13_161 = true ∧
    basicTree 13 161 base13_161 = true := by
  have h : (initialOK (boxAt 13 161) (cachedGrid 13 161) base13_161 &&
      basicTree 13 161 base13_161) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_161 : Prepared 13 161 := Or.inr ⟨base13_161,init13_161⟩
def base13_162 : Nat := baseWord 13 162
theorem init13_162 : initialOK (boxAt 13 162) (cachedGrid 13 162) base13_162 = true ∧
    basicTree 13 162 base13_162 = true := by
  have h : (initialOK (boxAt 13 162) (cachedGrid 13 162) base13_162 &&
      basicTree 13 162 base13_162) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_162 : Prepared 13 162 := Or.inr ⟨base13_162,init13_162⟩
def base13_163 : Nat := baseWord 13 163
theorem init13_163 : initialOK (boxAt 13 163) (cachedGrid 13 163) base13_163 = true ∧
    basicTree 13 163 base13_163 = true := by
  have h : (initialOK (boxAt 13 163) (cachedGrid 13 163) base13_163 &&
      basicTree 13 163 base13_163) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_163 : Prepared 13 163 := Or.inr ⟨base13_163,init13_163⟩
def base13_164 : Nat := baseWord 13 164
theorem init13_164 : initialOK (boxAt 13 164) (cachedGrid 13 164) base13_164 = true ∧
    basicTree 13 164 base13_164 = true := by
  have h : (initialOK (boxAt 13 164) (cachedGrid 13 164) base13_164 &&
      basicTree 13 164 base13_164) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_164 : Prepared 13 164 := Or.inr ⟨base13_164,init13_164⟩
def base13_165 : Nat := baseWord 13 165
theorem init13_165 : initialOK (boxAt 13 165) (cachedGrid 13 165) base13_165 = true ∧
    basicTree 13 165 base13_165 = true := by
  have h : (initialOK (boxAt 13 165) (cachedGrid 13 165) base13_165 &&
      basicTree 13 165 base13_165) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_165 : Prepared 13 165 := Or.inr ⟨base13_165,init13_165⟩
def base13_166 : Nat := baseWord 13 166
theorem init13_166 : initialOK (boxAt 13 166) (cachedGrid 13 166) base13_166 = true ∧
    basicTree 13 166 base13_166 = true := by
  have h : (initialOK (boxAt 13 166) (cachedGrid 13 166) base13_166 &&
      basicTree 13 166 base13_166) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_166 : Prepared 13 166 := Or.inr ⟨base13_166,init13_166⟩
def base13_167 : Nat := baseWord 13 167
theorem init13_167 : initialOK (boxAt 13 167) (cachedGrid 13 167) base13_167 = true ∧
    basicTree 13 167 base13_167 = true := by
  have h : (initialOK (boxAt 13 167) (cachedGrid 13 167) base13_167 &&
      basicTree 13 167 base13_167) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_167 : Prepared 13 167 := Or.inr ⟨base13_167,init13_167⟩
def base13_168 : Nat := baseWord 13 168
theorem init13_168 : initialOK (boxAt 13 168) (cachedGrid 13 168) base13_168 = true ∧
    basicTree 13 168 base13_168 = true := by
  have h : (initialOK (boxAt 13 168) (cachedGrid 13 168) base13_168 &&
      basicTree 13 168 base13_168) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_168 : Prepared 13 168 := Or.inr ⟨base13_168,init13_168⟩
def base13_169 : Nat := baseWord 13 169
theorem init13_169 : initialOK (boxAt 13 169) (cachedGrid 13 169) base13_169 = true ∧
    basicTree 13 169 base13_169 = true := by
  have h : (initialOK (boxAt 13 169) (cachedGrid 13 169) base13_169 &&
      basicTree 13 169 base13_169) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_169 : Prepared 13 169 := Or.inr ⟨base13_169,init13_169⟩
def base13_170 : Nat := baseWord 13 170
theorem init13_170 : initialOK (boxAt 13 170) (cachedGrid 13 170) base13_170 = true ∧
    basicTree 13 170 base13_170 = true := by
  have h : (initialOK (boxAt 13 170) (cachedGrid 13 170) base13_170 &&
      basicTree 13 170 base13_170) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_170 : Prepared 13 170 := Or.inr ⟨base13_170,init13_170⟩
def base13_171 : Nat := baseWord 13 171
theorem init13_171 : initialOK (boxAt 13 171) (cachedGrid 13 171) base13_171 = true ∧
    basicTree 13 171 base13_171 = true := by
  have h : (initialOK (boxAt 13 171) (cachedGrid 13 171) base13_171 &&
      basicTree 13 171 base13_171) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_171 : Prepared 13 171 := Or.inr ⟨base13_171,init13_171⟩
def base13_172 : Nat := baseWord 13 172
theorem init13_172 : initialOK (boxAt 13 172) (cachedGrid 13 172) base13_172 = true ∧
    basicTree 13 172 base13_172 = true := by
  have h : (initialOK (boxAt 13 172) (cachedGrid 13 172) base13_172 &&
      basicTree 13 172 base13_172) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_172 : Prepared 13 172 := Or.inr ⟨base13_172,init13_172⟩
def base13_173 : Nat := baseWord 13 173
theorem init13_173 : initialOK (boxAt 13 173) (cachedGrid 13 173) base13_173 = true ∧
    basicTree 13 173 base13_173 = true := by
  have h : (initialOK (boxAt 13 173) (cachedGrid 13 173) base13_173 &&
      basicTree 13 173 base13_173) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_173 : Prepared 13 173 := Or.inr ⟨base13_173,init13_173⟩
def base13_174 : Nat := baseWord 13 174
theorem init13_174 : initialOK (boxAt 13 174) (cachedGrid 13 174) base13_174 = true ∧
    basicTree 13 174 base13_174 = true := by
  have h : (initialOK (boxAt 13 174) (cachedGrid 13 174) base13_174 &&
      basicTree 13 174 base13_174) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_174 : Prepared 13 174 := Or.inr ⟨base13_174,init13_174⟩
def base13_175 : Nat := baseWord 13 175
theorem init13_175 : initialOK (boxAt 13 175) (cachedGrid 13 175) base13_175 = true ∧
    basicTree 13 175 base13_175 = true := by
  have h : (initialOK (boxAt 13 175) (cachedGrid 13 175) base13_175 &&
      basicTree 13 175 base13_175) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_175 : Prepared 13 175 := Or.inr ⟨base13_175,init13_175⟩

end Stage8Universal.D512
