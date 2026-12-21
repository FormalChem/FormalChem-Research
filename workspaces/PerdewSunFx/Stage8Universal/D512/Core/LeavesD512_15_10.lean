import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep15_160 : Prepared 15 160 := Or.inl (by decide +kernel)
def base15_161 : Nat := baseWord 15 161
theorem init15_161 : initialOK (boxAt 15 161) (cachedGrid 15 161) base15_161 = true ∧
    basicTree 15 161 base15_161 = true := by
  have h : (initialOK (boxAt 15 161) (cachedGrid 15 161) base15_161 &&
      basicTree 15 161 base15_161) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 161 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_161 : Prepared 15 161 := Or.inr ⟨base15_161,init15_161⟩
def base15_162 : Nat := baseWord 15 162
theorem init15_162 : initialOK (boxAt 15 162) (cachedGrid 15 162) base15_162 = true ∧
    basicTree 15 162 base15_162 = true := by
  have h : (initialOK (boxAt 15 162) (cachedGrid 15 162) base15_162 &&
      basicTree 15 162 base15_162) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 162 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_162 : Prepared 15 162 := Or.inr ⟨base15_162,init15_162⟩
def base15_163 : Nat := baseWord 15 163
theorem init15_163 : initialOK (boxAt 15 163) (cachedGrid 15 163) base15_163 = true ∧
    basicTree 15 163 base15_163 = true := by
  have h : (initialOK (boxAt 15 163) (cachedGrid 15 163) base15_163 &&
      basicTree 15 163 base15_163) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 163 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_163 : Prepared 15 163 := Or.inr ⟨base15_163,init15_163⟩
def base15_164 : Nat := baseWord 15 164
theorem init15_164 : initialOK (boxAt 15 164) (cachedGrid 15 164) base15_164 = true ∧
    basicTree 15 164 base15_164 = true := by
  have h : (initialOK (boxAt 15 164) (cachedGrid 15 164) base15_164 &&
      basicTree 15 164 base15_164) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 164 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_164 : Prepared 15 164 := Or.inr ⟨base15_164,init15_164⟩
def base15_165 : Nat := baseWord 15 165
theorem init15_165 : initialOK (boxAt 15 165) (cachedGrid 15 165) base15_165 = true ∧
    basicTree 15 165 base15_165 = true := by
  have h : (initialOK (boxAt 15 165) (cachedGrid 15 165) base15_165 &&
      basicTree 15 165 base15_165) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 165 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_165 : Prepared 15 165 := Or.inr ⟨base15_165,init15_165⟩
def base15_166 : Nat := baseWord 15 166
theorem init15_166 : initialOK (boxAt 15 166) (cachedGrid 15 166) base15_166 = true ∧
    basicTree 15 166 base15_166 = true := by
  have h : (initialOK (boxAt 15 166) (cachedGrid 15 166) base15_166 &&
      basicTree 15 166 base15_166) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 166 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_166 : Prepared 15 166 := Or.inr ⟨base15_166,init15_166⟩
def base15_167 : Nat := baseWord 15 167
theorem init15_167 : initialOK (boxAt 15 167) (cachedGrid 15 167) base15_167 = true ∧
    basicTree 15 167 base15_167 = true := by
  have h : (initialOK (boxAt 15 167) (cachedGrid 15 167) base15_167 &&
      basicTree 15 167 base15_167) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_167 : Prepared 15 167 := Or.inr ⟨base15_167,init15_167⟩
def base15_168 : Nat := baseWord 15 168
theorem init15_168 : initialOK (boxAt 15 168) (cachedGrid 15 168) base15_168 = true ∧
    basicTree 15 168 base15_168 = true := by
  have h : (initialOK (boxAt 15 168) (cachedGrid 15 168) base15_168 &&
      basicTree 15 168 base15_168) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_168 : Prepared 15 168 := Or.inr ⟨base15_168,init15_168⟩
def base15_169 : Nat := baseWord 15 169
theorem init15_169 : initialOK (boxAt 15 169) (cachedGrid 15 169) base15_169 = true ∧
    basicTree 15 169 base15_169 = true := by
  have h : (initialOK (boxAt 15 169) (cachedGrid 15 169) base15_169 &&
      basicTree 15 169 base15_169) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_169 : Prepared 15 169 := Or.inr ⟨base15_169,init15_169⟩
def base15_170 : Nat := baseWord 15 170
theorem init15_170 : initialOK (boxAt 15 170) (cachedGrid 15 170) base15_170 = true ∧
    basicTree 15 170 base15_170 = true := by
  have h : (initialOK (boxAt 15 170) (cachedGrid 15 170) base15_170 &&
      basicTree 15 170 base15_170) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_170 : Prepared 15 170 := Or.inr ⟨base15_170,init15_170⟩
def base15_171 : Nat := baseWord 15 171
theorem init15_171 : initialOK (boxAt 15 171) (cachedGrid 15 171) base15_171 = true ∧
    basicTree 15 171 base15_171 = true := by
  have h : (initialOK (boxAt 15 171) (cachedGrid 15 171) base15_171 &&
      basicTree 15 171 base15_171) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_171 : Prepared 15 171 := Or.inr ⟨base15_171,init15_171⟩
def base15_172 : Nat := baseWord 15 172
theorem init15_172 : initialOK (boxAt 15 172) (cachedGrid 15 172) base15_172 = true ∧
    basicTree 15 172 base15_172 = true := by
  have h : (initialOK (boxAt 15 172) (cachedGrid 15 172) base15_172 &&
      basicTree 15 172 base15_172) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_172 : Prepared 15 172 := Or.inr ⟨base15_172,init15_172⟩
def base15_173 : Nat := baseWord 15 173
theorem init15_173 : initialOK (boxAt 15 173) (cachedGrid 15 173) base15_173 = true ∧
    basicTree 15 173 base15_173 = true := by
  have h : (initialOK (boxAt 15 173) (cachedGrid 15 173) base15_173 &&
      basicTree 15 173 base15_173) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_173 : Prepared 15 173 := Or.inr ⟨base15_173,init15_173⟩
def base15_174 : Nat := baseWord 15 174
theorem init15_174 : initialOK (boxAt 15 174) (cachedGrid 15 174) base15_174 = true ∧
    basicTree 15 174 base15_174 = true := by
  have h : (initialOK (boxAt 15 174) (cachedGrid 15 174) base15_174 &&
      basicTree 15 174 base15_174) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_174 : Prepared 15 174 := Or.inr ⟨base15_174,init15_174⟩
def base15_175 : Nat := baseWord 15 175
theorem init15_175 : initialOK (boxAt 15 175) (cachedGrid 15 175) base15_175 = true ∧
    basicTree 15 175 base15_175 = true := by
  have h : (initialOK (boxAt 15 175) (cachedGrid 15 175) base15_175 &&
      basicTree 15 175 base15_175) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_175 : Prepared 15 175 := Or.inr ⟨base15_175,init15_175⟩

end Stage8Universal.D512
