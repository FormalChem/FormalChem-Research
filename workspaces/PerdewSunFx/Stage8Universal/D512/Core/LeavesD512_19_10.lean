import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep19_160 : Prepared 19 160 := Or.inl (by decide +kernel)
theorem prep19_161 : Prepared 19 161 := Or.inl (by decide +kernel)
theorem prep19_162 : Prepared 19 162 := Or.inl (by decide +kernel)
def base19_163 : Nat := baseWord 19 163
theorem init19_163 : initialOK (boxAt 19 163) (cachedGrid 19 163) base19_163 = true ∧
    basicTree 19 163 base19_163 = true := by
  have h : (initialOK (boxAt 19 163) (cachedGrid 19 163) base19_163 &&
      basicTree 19 163 base19_163) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_163 : Prepared 19 163 := Or.inr ⟨base19_163,init19_163⟩
def base19_164 : Nat := baseWord 19 164
theorem init19_164 : initialOK (boxAt 19 164) (cachedGrid 19 164) base19_164 = true ∧
    basicTree 19 164 base19_164 = true := by
  have h : (initialOK (boxAt 19 164) (cachedGrid 19 164) base19_164 &&
      basicTree 19 164 base19_164) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_164 : Prepared 19 164 := Or.inr ⟨base19_164,init19_164⟩
def base19_165 : Nat := baseWord 19 165
theorem init19_165 : initialOK (boxAt 19 165) (cachedGrid 19 165) base19_165 = true ∧
    basicTree 19 165 base19_165 = true := by
  have h : (initialOK (boxAt 19 165) (cachedGrid 19 165) base19_165 &&
      basicTree 19 165 base19_165) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_165 : Prepared 19 165 := Or.inr ⟨base19_165,init19_165⟩
def base19_166 : Nat := baseWord 19 166
theorem init19_166 : initialOK (boxAt 19 166) (cachedGrid 19 166) base19_166 = true ∧
    basicTree 19 166 base19_166 = true := by
  have h : (initialOK (boxAt 19 166) (cachedGrid 19 166) base19_166 &&
      basicTree 19 166 base19_166) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_166 : Prepared 19 166 := Or.inr ⟨base19_166,init19_166⟩
def base19_167 : Nat := baseWord 19 167
theorem init19_167 : initialOK (boxAt 19 167) (cachedGrid 19 167) base19_167 = true ∧
    basicTree 19 167 base19_167 = true := by
  have h : (initialOK (boxAt 19 167) (cachedGrid 19 167) base19_167 &&
      basicTree 19 167 base19_167) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_167 : Prepared 19 167 := Or.inr ⟨base19_167,init19_167⟩
def base19_168 : Nat := baseWord 19 168
theorem init19_168 : initialOK (boxAt 19 168) (cachedGrid 19 168) base19_168 = true ∧
    basicTree 19 168 base19_168 = true := by
  have h : (initialOK (boxAt 19 168) (cachedGrid 19 168) base19_168 &&
      basicTree 19 168 base19_168) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_168 : Prepared 19 168 := Or.inr ⟨base19_168,init19_168⟩
def base19_169 : Nat := baseWord 19 169
theorem init19_169 : initialOK (boxAt 19 169) (cachedGrid 19 169) base19_169 = true ∧
    basicTree 19 169 base19_169 = true := by
  have h : (initialOK (boxAt 19 169) (cachedGrid 19 169) base19_169 &&
      basicTree 19 169 base19_169) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_169 : Prepared 19 169 := Or.inr ⟨base19_169,init19_169⟩
def base19_170 : Nat := baseWord 19 170
theorem init19_170 : initialOK (boxAt 19 170) (cachedGrid 19 170) base19_170 = true ∧
    basicTree 19 170 base19_170 = true := by
  have h : (initialOK (boxAt 19 170) (cachedGrid 19 170) base19_170 &&
      basicTree 19 170 base19_170) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_170 : Prepared 19 170 := Or.inr ⟨base19_170,init19_170⟩
def base19_171 : Nat := baseWord 19 171
theorem init19_171 : initialOK (boxAt 19 171) (cachedGrid 19 171) base19_171 = true ∧
    basicTree 19 171 base19_171 = true := by
  have h : (initialOK (boxAt 19 171) (cachedGrid 19 171) base19_171 &&
      basicTree 19 171 base19_171) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_171 : Prepared 19 171 := Or.inr ⟨base19_171,init19_171⟩
def base19_172 : Nat := baseWord 19 172
theorem init19_172 : initialOK (boxAt 19 172) (cachedGrid 19 172) base19_172 = true ∧
    basicTree 19 172 base19_172 = true := by
  have h : (initialOK (boxAt 19 172) (cachedGrid 19 172) base19_172 &&
      basicTree 19 172 base19_172) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_172 : Prepared 19 172 := Or.inr ⟨base19_172,init19_172⟩
def base19_173 : Nat := baseWord 19 173
theorem init19_173 : initialOK (boxAt 19 173) (cachedGrid 19 173) base19_173 = true ∧
    basicTree 19 173 base19_173 = true := by
  have h : (initialOK (boxAt 19 173) (cachedGrid 19 173) base19_173 &&
      basicTree 19 173 base19_173) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_173 : Prepared 19 173 := Or.inr ⟨base19_173,init19_173⟩
def base19_174 : Nat := baseWord 19 174
theorem init19_174 : initialOK (boxAt 19 174) (cachedGrid 19 174) base19_174 = true ∧
    basicTree 19 174 base19_174 = true := by
  have h : (initialOK (boxAt 19 174) (cachedGrid 19 174) base19_174 &&
      basicTree 19 174 base19_174) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_174 : Prepared 19 174 := Or.inr ⟨base19_174,init19_174⟩
def base19_175 : Nat := baseWord 19 175
theorem init19_175 : initialOK (boxAt 19 175) (cachedGrid 19 175) base19_175 = true ∧
    basicTree 19 175 base19_175 = true := by
  have h : (initialOK (boxAt 19 175) (cachedGrid 19 175) base19_175 &&
      basicTree 19 175 base19_175) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_175 : Prepared 19 175 := Or.inr ⟨base19_175,init19_175⟩

end Stage8Universal.D512
