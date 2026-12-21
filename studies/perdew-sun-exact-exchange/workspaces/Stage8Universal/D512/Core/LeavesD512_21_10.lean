import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep21_160 : Prepared 21 160 := Or.inl (by decide +kernel)
theorem prep21_161 : Prepared 21 161 := Or.inl (by decide +kernel)
theorem prep21_162 : Prepared 21 162 := Or.inl (by decide +kernel)
theorem prep21_163 : Prepared 21 163 := Or.inl (by decide +kernel)
def base21_164 : Nat := baseWord 21 164
theorem init21_164 : initialOK (boxAt 21 164) (cachedGrid 21 164) base21_164 = true ∧
    basicTree 21 164 base21_164 = true := by
  have h : (initialOK (boxAt 21 164) (cachedGrid 21 164) base21_164 &&
      basicTree 21 164 base21_164) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_164 : Prepared 21 164 := Or.inr ⟨base21_164,init21_164⟩
def base21_165 : Nat := baseWord 21 165
theorem init21_165 : initialOK (boxAt 21 165) (cachedGrid 21 165) base21_165 = true ∧
    basicTree 21 165 base21_165 = true := by
  have h : (initialOK (boxAt 21 165) (cachedGrid 21 165) base21_165 &&
      basicTree 21 165 base21_165) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_165 : Prepared 21 165 := Or.inr ⟨base21_165,init21_165⟩
def base21_166 : Nat := baseWord 21 166
theorem init21_166 : initialOK (boxAt 21 166) (cachedGrid 21 166) base21_166 = true ∧
    basicTree 21 166 base21_166 = true := by
  have h : (initialOK (boxAt 21 166) (cachedGrid 21 166) base21_166 &&
      basicTree 21 166 base21_166) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_166 : Prepared 21 166 := Or.inr ⟨base21_166,init21_166⟩
def base21_167 : Nat := baseWord 21 167
theorem init21_167 : initialOK (boxAt 21 167) (cachedGrid 21 167) base21_167 = true ∧
    basicTree 21 167 base21_167 = true := by
  have h : (initialOK (boxAt 21 167) (cachedGrid 21 167) base21_167 &&
      basicTree 21 167 base21_167) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_167 : Prepared 21 167 := Or.inr ⟨base21_167,init21_167⟩
def base21_168 : Nat := baseWord 21 168
theorem init21_168 : initialOK (boxAt 21 168) (cachedGrid 21 168) base21_168 = true ∧
    basicTree 21 168 base21_168 = true := by
  have h : (initialOK (boxAt 21 168) (cachedGrid 21 168) base21_168 &&
      basicTree 21 168 base21_168) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_168 : Prepared 21 168 := Or.inr ⟨base21_168,init21_168⟩
def base21_169 : Nat := baseWord 21 169
theorem init21_169 : initialOK (boxAt 21 169) (cachedGrid 21 169) base21_169 = true ∧
    basicTree 21 169 base21_169 = true := by
  have h : (initialOK (boxAt 21 169) (cachedGrid 21 169) base21_169 &&
      basicTree 21 169 base21_169) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_169 : Prepared 21 169 := Or.inr ⟨base21_169,init21_169⟩
def base21_170 : Nat := baseWord 21 170
theorem init21_170 : initialOK (boxAt 21 170) (cachedGrid 21 170) base21_170 = true ∧
    basicTree 21 170 base21_170 = true := by
  have h : (initialOK (boxAt 21 170) (cachedGrid 21 170) base21_170 &&
      basicTree 21 170 base21_170) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_170 : Prepared 21 170 := Or.inr ⟨base21_170,init21_170⟩
def base21_171 : Nat := baseWord 21 171
theorem init21_171 : initialOK (boxAt 21 171) (cachedGrid 21 171) base21_171 = true ∧
    basicTree 21 171 base21_171 = true := by
  have h : (initialOK (boxAt 21 171) (cachedGrid 21 171) base21_171 &&
      basicTree 21 171 base21_171) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_171 : Prepared 21 171 := Or.inr ⟨base21_171,init21_171⟩
def base21_172 : Nat := baseWord 21 172
theorem init21_172 : initialOK (boxAt 21 172) (cachedGrid 21 172) base21_172 = true ∧
    basicTree 21 172 base21_172 = true := by
  have h : (initialOK (boxAt 21 172) (cachedGrid 21 172) base21_172 &&
      basicTree 21 172 base21_172) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_172 : Prepared 21 172 := Or.inr ⟨base21_172,init21_172⟩
def base21_173 : Nat := baseWord 21 173
theorem init21_173 : initialOK (boxAt 21 173) (cachedGrid 21 173) base21_173 = true ∧
    basicTree 21 173 base21_173 = true := by
  have h : (initialOK (boxAt 21 173) (cachedGrid 21 173) base21_173 &&
      basicTree 21 173 base21_173) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_173 : Prepared 21 173 := Or.inr ⟨base21_173,init21_173⟩
def base21_174 : Nat := baseWord 21 174
theorem init21_174 : initialOK (boxAt 21 174) (cachedGrid 21 174) base21_174 = true ∧
    basicTree 21 174 base21_174 = true := by
  have h : (initialOK (boxAt 21 174) (cachedGrid 21 174) base21_174 &&
      basicTree 21 174 base21_174) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_174 : Prepared 21 174 := Or.inr ⟨base21_174,init21_174⟩
def base21_175 : Nat := baseWord 21 175
theorem init21_175 : initialOK (boxAt 21 175) (cachedGrid 21 175) base21_175 = true ∧
    basicTree 21 175 base21_175 = true := by
  have h : (initialOK (boxAt 21 175) (cachedGrid 21 175) base21_175 &&
      basicTree 21 175 base21_175) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_175 : Prepared 21 175 := Or.inr ⟨base21_175,init21_175⟩

end Stage8Universal.D512
