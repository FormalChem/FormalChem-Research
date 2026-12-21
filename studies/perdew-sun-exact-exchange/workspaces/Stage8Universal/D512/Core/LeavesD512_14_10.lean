import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep14_160 : Prepared 14 160 := Or.inl (by decide +kernel)
def base14_161 : Nat := baseWord 14 161
theorem init14_161 : initialOK (boxAt 14 161) (cachedGrid 14 161) base14_161 = true ∧
    basicTree 14 161 base14_161 = true := by
  have h : (initialOK (boxAt 14 161) (cachedGrid 14 161) base14_161 &&
      basicTree 14 161 base14_161) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_161 : Prepared 14 161 := Or.inr ⟨base14_161,init14_161⟩
def base14_162 : Nat := baseWord 14 162
theorem init14_162 : initialOK (boxAt 14 162) (cachedGrid 14 162) base14_162 = true ∧
    basicTree 14 162 base14_162 = true := by
  have h : (initialOK (boxAt 14 162) (cachedGrid 14 162) base14_162 &&
      basicTree 14 162 base14_162) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_162 : Prepared 14 162 := Or.inr ⟨base14_162,init14_162⟩
def base14_163 : Nat := baseWord 14 163
theorem init14_163 : initialOK (boxAt 14 163) (cachedGrid 14 163) base14_163 = true ∧
    basicTree 14 163 base14_163 = true := by
  have h : (initialOK (boxAt 14 163) (cachedGrid 14 163) base14_163 &&
      basicTree 14 163 base14_163) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_163 : Prepared 14 163 := Or.inr ⟨base14_163,init14_163⟩
def base14_164 : Nat := baseWord 14 164
theorem init14_164 : initialOK (boxAt 14 164) (cachedGrid 14 164) base14_164 = true ∧
    basicTree 14 164 base14_164 = true := by
  have h : (initialOK (boxAt 14 164) (cachedGrid 14 164) base14_164 &&
      basicTree 14 164 base14_164) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_164 : Prepared 14 164 := Or.inr ⟨base14_164,init14_164⟩
def base14_165 : Nat := baseWord 14 165
theorem init14_165 : initialOK (boxAt 14 165) (cachedGrid 14 165) base14_165 = true ∧
    basicTree 14 165 base14_165 = true := by
  have h : (initialOK (boxAt 14 165) (cachedGrid 14 165) base14_165 &&
      basicTree 14 165 base14_165) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_165 : Prepared 14 165 := Or.inr ⟨base14_165,init14_165⟩
def base14_166 : Nat := baseWord 14 166
theorem init14_166 : initialOK (boxAt 14 166) (cachedGrid 14 166) base14_166 = true ∧
    basicTree 14 166 base14_166 = true := by
  have h : (initialOK (boxAt 14 166) (cachedGrid 14 166) base14_166 &&
      basicTree 14 166 base14_166) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_166 : Prepared 14 166 := Or.inr ⟨base14_166,init14_166⟩
def base14_167 : Nat := baseWord 14 167
theorem init14_167 : initialOK (boxAt 14 167) (cachedGrid 14 167) base14_167 = true ∧
    basicTree 14 167 base14_167 = true := by
  have h : (initialOK (boxAt 14 167) (cachedGrid 14 167) base14_167 &&
      basicTree 14 167 base14_167) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_167 : Prepared 14 167 := Or.inr ⟨base14_167,init14_167⟩
def base14_168 : Nat := baseWord 14 168
theorem init14_168 : initialOK (boxAt 14 168) (cachedGrid 14 168) base14_168 = true ∧
    basicTree 14 168 base14_168 = true := by
  have h : (initialOK (boxAt 14 168) (cachedGrid 14 168) base14_168 &&
      basicTree 14 168 base14_168) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_168 : Prepared 14 168 := Or.inr ⟨base14_168,init14_168⟩
def base14_169 : Nat := baseWord 14 169
theorem init14_169 : initialOK (boxAt 14 169) (cachedGrid 14 169) base14_169 = true ∧
    basicTree 14 169 base14_169 = true := by
  have h : (initialOK (boxAt 14 169) (cachedGrid 14 169) base14_169 &&
      basicTree 14 169 base14_169) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_169 : Prepared 14 169 := Or.inr ⟨base14_169,init14_169⟩
def base14_170 : Nat := baseWord 14 170
theorem init14_170 : initialOK (boxAt 14 170) (cachedGrid 14 170) base14_170 = true ∧
    basicTree 14 170 base14_170 = true := by
  have h : (initialOK (boxAt 14 170) (cachedGrid 14 170) base14_170 &&
      basicTree 14 170 base14_170) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_170 : Prepared 14 170 := Or.inr ⟨base14_170,init14_170⟩
def base14_171 : Nat := baseWord 14 171
theorem init14_171 : initialOK (boxAt 14 171) (cachedGrid 14 171) base14_171 = true ∧
    basicTree 14 171 base14_171 = true := by
  have h : (initialOK (boxAt 14 171) (cachedGrid 14 171) base14_171 &&
      basicTree 14 171 base14_171) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_171 : Prepared 14 171 := Or.inr ⟨base14_171,init14_171⟩
def base14_172 : Nat := baseWord 14 172
theorem init14_172 : initialOK (boxAt 14 172) (cachedGrid 14 172) base14_172 = true ∧
    basicTree 14 172 base14_172 = true := by
  have h : (initialOK (boxAt 14 172) (cachedGrid 14 172) base14_172 &&
      basicTree 14 172 base14_172) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_172 : Prepared 14 172 := Or.inr ⟨base14_172,init14_172⟩
def base14_173 : Nat := baseWord 14 173
theorem init14_173 : initialOK (boxAt 14 173) (cachedGrid 14 173) base14_173 = true ∧
    basicTree 14 173 base14_173 = true := by
  have h : (initialOK (boxAt 14 173) (cachedGrid 14 173) base14_173 &&
      basicTree 14 173 base14_173) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_173 : Prepared 14 173 := Or.inr ⟨base14_173,init14_173⟩
def base14_174 : Nat := baseWord 14 174
theorem init14_174 : initialOK (boxAt 14 174) (cachedGrid 14 174) base14_174 = true ∧
    basicTree 14 174 base14_174 = true := by
  have h : (initialOK (boxAt 14 174) (cachedGrid 14 174) base14_174 &&
      basicTree 14 174 base14_174) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_174 : Prepared 14 174 := Or.inr ⟨base14_174,init14_174⟩
def base14_175 : Nat := baseWord 14 175
theorem init14_175 : initialOK (boxAt 14 175) (cachedGrid 14 175) base14_175 = true ∧
    basicTree 14 175 base14_175 = true := by
  have h : (initialOK (boxAt 14 175) (cachedGrid 14 175) base14_175 &&
      basicTree 14 175 base14_175) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_175 : Prepared 14 175 := Or.inr ⟨base14_175,init14_175⟩

end Stage8Universal.D512
