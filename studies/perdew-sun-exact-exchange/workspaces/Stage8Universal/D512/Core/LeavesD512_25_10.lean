import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep25_160 : Prepared 25 160 := Or.inl (by decide +kernel)
theorem prep25_161 : Prepared 25 161 := Or.inl (by decide +kernel)
theorem prep25_162 : Prepared 25 162 := Or.inl (by decide +kernel)
theorem prep25_163 : Prepared 25 163 := Or.inl (by decide +kernel)
theorem prep25_164 : Prepared 25 164 := Or.inl (by decide +kernel)
theorem prep25_165 : Prepared 25 165 := Or.inl (by decide +kernel)
def base25_166 : Nat := baseWord 25 166
theorem init25_166 : initialOK (boxAt 25 166) (cachedGrid 25 166) base25_166 = true ∧
    basicTree 25 166 base25_166 = true := by
  have h : (initialOK (boxAt 25 166) (cachedGrid 25 166) base25_166 &&
      basicTree 25 166 base25_166) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_166 : Prepared 25 166 := Or.inr ⟨base25_166,init25_166⟩
def base25_167 : Nat := baseWord 25 167
theorem init25_167 : initialOK (boxAt 25 167) (cachedGrid 25 167) base25_167 = true ∧
    basicTree 25 167 base25_167 = true := by
  have h : (initialOK (boxAt 25 167) (cachedGrid 25 167) base25_167 &&
      basicTree 25 167 base25_167) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_167 : Prepared 25 167 := Or.inr ⟨base25_167,init25_167⟩
def base25_168 : Nat := baseWord 25 168
theorem init25_168 : initialOK (boxAt 25 168) (cachedGrid 25 168) base25_168 = true ∧
    basicTree 25 168 base25_168 = true := by
  have h : (initialOK (boxAt 25 168) (cachedGrid 25 168) base25_168 &&
      basicTree 25 168 base25_168) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_168 : Prepared 25 168 := Or.inr ⟨base25_168,init25_168⟩
def base25_169 : Nat := baseWord 25 169
theorem init25_169 : initialOK (boxAt 25 169) (cachedGrid 25 169) base25_169 = true ∧
    basicTree 25 169 base25_169 = true := by
  have h : (initialOK (boxAt 25 169) (cachedGrid 25 169) base25_169 &&
      basicTree 25 169 base25_169) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_169 : Prepared 25 169 := Or.inr ⟨base25_169,init25_169⟩
def base25_170 : Nat := baseWord 25 170
theorem init25_170 : initialOK (boxAt 25 170) (cachedGrid 25 170) base25_170 = true ∧
    basicTree 25 170 base25_170 = true := by
  have h : (initialOK (boxAt 25 170) (cachedGrid 25 170) base25_170 &&
      basicTree 25 170 base25_170) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_170 : Prepared 25 170 := Or.inr ⟨base25_170,init25_170⟩
def base25_171 : Nat := baseWord 25 171
theorem init25_171 : initialOK (boxAt 25 171) (cachedGrid 25 171) base25_171 = true ∧
    basicTree 25 171 base25_171 = true := by
  have h : (initialOK (boxAt 25 171) (cachedGrid 25 171) base25_171 &&
      basicTree 25 171 base25_171) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_171 : Prepared 25 171 := Or.inr ⟨base25_171,init25_171⟩
def base25_172 : Nat := baseWord 25 172
theorem init25_172 : initialOK (boxAt 25 172) (cachedGrid 25 172) base25_172 = true ∧
    basicTree 25 172 base25_172 = true := by
  have h : (initialOK (boxAt 25 172) (cachedGrid 25 172) base25_172 &&
      basicTree 25 172 base25_172) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_172 : Prepared 25 172 := Or.inr ⟨base25_172,init25_172⟩
def base25_173 : Nat := baseWord 25 173
theorem init25_173 : initialOK (boxAt 25 173) (cachedGrid 25 173) base25_173 = true ∧
    basicTree 25 173 base25_173 = true := by
  have h : (initialOK (boxAt 25 173) (cachedGrid 25 173) base25_173 &&
      basicTree 25 173 base25_173) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_173 : Prepared 25 173 := Or.inr ⟨base25_173,init25_173⟩
def base25_174 : Nat := baseWord 25 174
theorem init25_174 : initialOK (boxAt 25 174) (cachedGrid 25 174) base25_174 = true ∧
    basicTree 25 174 base25_174 = true := by
  have h : (initialOK (boxAt 25 174) (cachedGrid 25 174) base25_174 &&
      basicTree 25 174 base25_174) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_174 : Prepared 25 174 := Or.inr ⟨base25_174,init25_174⟩
def base25_175 : Nat := baseWord 25 175
theorem init25_175 : initialOK (boxAt 25 175) (cachedGrid 25 175) base25_175 = true ∧
    basicTree 25 175 base25_175 = true := by
  have h : (initialOK (boxAt 25 175) (cachedGrid 25 175) base25_175 &&
      basicTree 25 175 base25_175) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_175 : Prepared 25 175 := Or.inr ⟨base25_175,init25_175⟩

end Stage8Universal.D512
