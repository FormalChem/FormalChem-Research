import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep23_160 : Prepared 23 160 := Or.inl (by decide +kernel)
theorem prep23_161 : Prepared 23 161 := Or.inl (by decide +kernel)
theorem prep23_162 : Prepared 23 162 := Or.inl (by decide +kernel)
theorem prep23_163 : Prepared 23 163 := Or.inl (by decide +kernel)
theorem prep23_164 : Prepared 23 164 := Or.inl (by decide +kernel)
def base23_165 : Nat := baseWord 23 165
theorem init23_165 : initialOK (boxAt 23 165) (cachedGrid 23 165) base23_165 = true ∧
    basicTree 23 165 base23_165 = true := by
  have h : (initialOK (boxAt 23 165) (cachedGrid 23 165) base23_165 &&
      basicTree 23 165 base23_165) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_165 : Prepared 23 165 := Or.inr ⟨base23_165,init23_165⟩
def base23_166 : Nat := baseWord 23 166
theorem init23_166 : initialOK (boxAt 23 166) (cachedGrid 23 166) base23_166 = true ∧
    basicTree 23 166 base23_166 = true := by
  have h : (initialOK (boxAt 23 166) (cachedGrid 23 166) base23_166 &&
      basicTree 23 166 base23_166) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_166 : Prepared 23 166 := Or.inr ⟨base23_166,init23_166⟩
def base23_167 : Nat := baseWord 23 167
theorem init23_167 : initialOK (boxAt 23 167) (cachedGrid 23 167) base23_167 = true ∧
    basicTree 23 167 base23_167 = true := by
  have h : (initialOK (boxAt 23 167) (cachedGrid 23 167) base23_167 &&
      basicTree 23 167 base23_167) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_167 : Prepared 23 167 := Or.inr ⟨base23_167,init23_167⟩
def base23_168 : Nat := baseWord 23 168
theorem init23_168 : initialOK (boxAt 23 168) (cachedGrid 23 168) base23_168 = true ∧
    basicTree 23 168 base23_168 = true := by
  have h : (initialOK (boxAt 23 168) (cachedGrid 23 168) base23_168 &&
      basicTree 23 168 base23_168) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_168 : Prepared 23 168 := Or.inr ⟨base23_168,init23_168⟩
def base23_169 : Nat := baseWord 23 169
theorem init23_169 : initialOK (boxAt 23 169) (cachedGrid 23 169) base23_169 = true ∧
    basicTree 23 169 base23_169 = true := by
  have h : (initialOK (boxAt 23 169) (cachedGrid 23 169) base23_169 &&
      basicTree 23 169 base23_169) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_169 : Prepared 23 169 := Or.inr ⟨base23_169,init23_169⟩
def base23_170 : Nat := baseWord 23 170
theorem init23_170 : initialOK (boxAt 23 170) (cachedGrid 23 170) base23_170 = true ∧
    basicTree 23 170 base23_170 = true := by
  have h : (initialOK (boxAt 23 170) (cachedGrid 23 170) base23_170 &&
      basicTree 23 170 base23_170) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_170 : Prepared 23 170 := Or.inr ⟨base23_170,init23_170⟩
def base23_171 : Nat := baseWord 23 171
theorem init23_171 : initialOK (boxAt 23 171) (cachedGrid 23 171) base23_171 = true ∧
    basicTree 23 171 base23_171 = true := by
  have h : (initialOK (boxAt 23 171) (cachedGrid 23 171) base23_171 &&
      basicTree 23 171 base23_171) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_171 : Prepared 23 171 := Or.inr ⟨base23_171,init23_171⟩
def base23_172 : Nat := baseWord 23 172
theorem init23_172 : initialOK (boxAt 23 172) (cachedGrid 23 172) base23_172 = true ∧
    basicTree 23 172 base23_172 = true := by
  have h : (initialOK (boxAt 23 172) (cachedGrid 23 172) base23_172 &&
      basicTree 23 172 base23_172) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_172 : Prepared 23 172 := Or.inr ⟨base23_172,init23_172⟩
def base23_173 : Nat := baseWord 23 173
theorem init23_173 : initialOK (boxAt 23 173) (cachedGrid 23 173) base23_173 = true ∧
    basicTree 23 173 base23_173 = true := by
  have h : (initialOK (boxAt 23 173) (cachedGrid 23 173) base23_173 &&
      basicTree 23 173 base23_173) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_173 : Prepared 23 173 := Or.inr ⟨base23_173,init23_173⟩
def base23_174 : Nat := baseWord 23 174
theorem init23_174 : initialOK (boxAt 23 174) (cachedGrid 23 174) base23_174 = true ∧
    basicTree 23 174 base23_174 = true := by
  have h : (initialOK (boxAt 23 174) (cachedGrid 23 174) base23_174 &&
      basicTree 23 174 base23_174) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_174 : Prepared 23 174 := Or.inr ⟨base23_174,init23_174⟩
def base23_175 : Nat := baseWord 23 175
theorem init23_175 : initialOK (boxAt 23 175) (cachedGrid 23 175) base23_175 = true ∧
    basicTree 23 175 base23_175 = true := by
  have h : (initialOK (boxAt 23 175) (cachedGrid 23 175) base23_175 &&
      basicTree 23 175 base23_175) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_175 : Prepared 23 175 := Or.inr ⟨base23_175,init23_175⟩

end Stage8Universal.D512
