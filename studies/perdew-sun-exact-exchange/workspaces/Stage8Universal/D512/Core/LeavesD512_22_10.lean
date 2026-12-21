import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep22_160 : Prepared 22 160 := Or.inl (by decide +kernel)
theorem prep22_161 : Prepared 22 161 := Or.inl (by decide +kernel)
theorem prep22_162 : Prepared 22 162 := Or.inl (by decide +kernel)
theorem prep22_163 : Prepared 22 163 := Or.inl (by decide +kernel)
def base22_164 : Nat := baseWord 22 164
theorem init22_164 : initialOK (boxAt 22 164) (cachedGrid 22 164) base22_164 = true ∧
    basicTree 22 164 base22_164 = true := by
  have h : (initialOK (boxAt 22 164) (cachedGrid 22 164) base22_164 &&
      basicTree 22 164 base22_164) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_164 : Prepared 22 164 := Or.inr ⟨base22_164,init22_164⟩
def base22_165 : Nat := baseWord 22 165
theorem init22_165 : initialOK (boxAt 22 165) (cachedGrid 22 165) base22_165 = true ∧
    basicTree 22 165 base22_165 = true := by
  have h : (initialOK (boxAt 22 165) (cachedGrid 22 165) base22_165 &&
      basicTree 22 165 base22_165) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_165 : Prepared 22 165 := Or.inr ⟨base22_165,init22_165⟩
def base22_166 : Nat := baseWord 22 166
theorem init22_166 : initialOK (boxAt 22 166) (cachedGrid 22 166) base22_166 = true ∧
    basicTree 22 166 base22_166 = true := by
  have h : (initialOK (boxAt 22 166) (cachedGrid 22 166) base22_166 &&
      basicTree 22 166 base22_166) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_166 : Prepared 22 166 := Or.inr ⟨base22_166,init22_166⟩
def base22_167 : Nat := baseWord 22 167
theorem init22_167 : initialOK (boxAt 22 167) (cachedGrid 22 167) base22_167 = true ∧
    basicTree 22 167 base22_167 = true := by
  have h : (initialOK (boxAt 22 167) (cachedGrid 22 167) base22_167 &&
      basicTree 22 167 base22_167) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_167 : Prepared 22 167 := Or.inr ⟨base22_167,init22_167⟩
def base22_168 : Nat := baseWord 22 168
theorem init22_168 : initialOK (boxAt 22 168) (cachedGrid 22 168) base22_168 = true ∧
    basicTree 22 168 base22_168 = true := by
  have h : (initialOK (boxAt 22 168) (cachedGrid 22 168) base22_168 &&
      basicTree 22 168 base22_168) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_168 : Prepared 22 168 := Or.inr ⟨base22_168,init22_168⟩
def base22_169 : Nat := baseWord 22 169
theorem init22_169 : initialOK (boxAt 22 169) (cachedGrid 22 169) base22_169 = true ∧
    basicTree 22 169 base22_169 = true := by
  have h : (initialOK (boxAt 22 169) (cachedGrid 22 169) base22_169 &&
      basicTree 22 169 base22_169) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_169 : Prepared 22 169 := Or.inr ⟨base22_169,init22_169⟩
def base22_170 : Nat := baseWord 22 170
theorem init22_170 : initialOK (boxAt 22 170) (cachedGrid 22 170) base22_170 = true ∧
    basicTree 22 170 base22_170 = true := by
  have h : (initialOK (boxAt 22 170) (cachedGrid 22 170) base22_170 &&
      basicTree 22 170 base22_170) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_170 : Prepared 22 170 := Or.inr ⟨base22_170,init22_170⟩
def base22_171 : Nat := baseWord 22 171
theorem init22_171 : initialOK (boxAt 22 171) (cachedGrid 22 171) base22_171 = true ∧
    basicTree 22 171 base22_171 = true := by
  have h : (initialOK (boxAt 22 171) (cachedGrid 22 171) base22_171 &&
      basicTree 22 171 base22_171) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_171 : Prepared 22 171 := Or.inr ⟨base22_171,init22_171⟩
def base22_172 : Nat := baseWord 22 172
theorem init22_172 : initialOK (boxAt 22 172) (cachedGrid 22 172) base22_172 = true ∧
    basicTree 22 172 base22_172 = true := by
  have h : (initialOK (boxAt 22 172) (cachedGrid 22 172) base22_172 &&
      basicTree 22 172 base22_172) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_172 : Prepared 22 172 := Or.inr ⟨base22_172,init22_172⟩
def base22_173 : Nat := baseWord 22 173
theorem init22_173 : initialOK (boxAt 22 173) (cachedGrid 22 173) base22_173 = true ∧
    basicTree 22 173 base22_173 = true := by
  have h : (initialOK (boxAt 22 173) (cachedGrid 22 173) base22_173 &&
      basicTree 22 173 base22_173) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_173 : Prepared 22 173 := Or.inr ⟨base22_173,init22_173⟩
def base22_174 : Nat := baseWord 22 174
theorem init22_174 : initialOK (boxAt 22 174) (cachedGrid 22 174) base22_174 = true ∧
    basicTree 22 174 base22_174 = true := by
  have h : (initialOK (boxAt 22 174) (cachedGrid 22 174) base22_174 &&
      basicTree 22 174 base22_174) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_174 : Prepared 22 174 := Or.inr ⟨base22_174,init22_174⟩
def base22_175 : Nat := baseWord 22 175
theorem init22_175 : initialOK (boxAt 22 175) (cachedGrid 22 175) base22_175 = true ∧
    basicTree 22 175 base22_175 = true := by
  have h : (initialOK (boxAt 22 175) (cachedGrid 22 175) base22_175 &&
      basicTree 22 175 base22_175) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_175 : Prepared 22 175 := Or.inr ⟨base22_175,init22_175⟩

end Stage8Universal.D512
