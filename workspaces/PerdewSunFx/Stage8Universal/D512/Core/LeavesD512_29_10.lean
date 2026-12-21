import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep29_160 : Prepared 29 160 := Or.inl (by decide +kernel)
theorem prep29_161 : Prepared 29 161 := Or.inl (by decide +kernel)
theorem prep29_162 : Prepared 29 162 := Or.inl (by decide +kernel)
theorem prep29_163 : Prepared 29 163 := Or.inl (by decide +kernel)
theorem prep29_164 : Prepared 29 164 := Or.inl (by decide +kernel)
theorem prep29_165 : Prepared 29 165 := Or.inl (by decide +kernel)
theorem prep29_166 : Prepared 29 166 := Or.inl (by decide +kernel)
theorem prep29_167 : Prepared 29 167 := Or.inl (by decide +kernel)
def base29_168 : Nat := baseWord 29 168
theorem init29_168 : initialOK (boxAt 29 168) (cachedGrid 29 168) base29_168 = true ∧
    basicTree 29 168 base29_168 = true := by
  have h : (initialOK (boxAt 29 168) (cachedGrid 29 168) base29_168 &&
      basicTree 29 168 base29_168) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_168 : Prepared 29 168 := Or.inr ⟨base29_168,init29_168⟩
def base29_169 : Nat := baseWord 29 169
theorem init29_169 : initialOK (boxAt 29 169) (cachedGrid 29 169) base29_169 = true ∧
    basicTree 29 169 base29_169 = true := by
  have h : (initialOK (boxAt 29 169) (cachedGrid 29 169) base29_169 &&
      basicTree 29 169 base29_169) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_169 : Prepared 29 169 := Or.inr ⟨base29_169,init29_169⟩
def base29_170 : Nat := baseWord 29 170
theorem init29_170 : initialOK (boxAt 29 170) (cachedGrid 29 170) base29_170 = true ∧
    basicTree 29 170 base29_170 = true := by
  have h : (initialOK (boxAt 29 170) (cachedGrid 29 170) base29_170 &&
      basicTree 29 170 base29_170) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_170 : Prepared 29 170 := Or.inr ⟨base29_170,init29_170⟩
def base29_171 : Nat := baseWord 29 171
theorem init29_171 : initialOK (boxAt 29 171) (cachedGrid 29 171) base29_171 = true ∧
    basicTree 29 171 base29_171 = true := by
  have h : (initialOK (boxAt 29 171) (cachedGrid 29 171) base29_171 &&
      basicTree 29 171 base29_171) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_171 : Prepared 29 171 := Or.inr ⟨base29_171,init29_171⟩
def base29_172 : Nat := baseWord 29 172
theorem init29_172 : initialOK (boxAt 29 172) (cachedGrid 29 172) base29_172 = true ∧
    basicTree 29 172 base29_172 = true := by
  have h : (initialOK (boxAt 29 172) (cachedGrid 29 172) base29_172 &&
      basicTree 29 172 base29_172) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_172 : Prepared 29 172 := Or.inr ⟨base29_172,init29_172⟩
def base29_173 : Nat := baseWord 29 173
theorem init29_173 : initialOK (boxAt 29 173) (cachedGrid 29 173) base29_173 = true ∧
    basicTree 29 173 base29_173 = true := by
  have h : (initialOK (boxAt 29 173) (cachedGrid 29 173) base29_173 &&
      basicTree 29 173 base29_173) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_173 : Prepared 29 173 := Or.inr ⟨base29_173,init29_173⟩
def base29_174 : Nat := baseWord 29 174
theorem init29_174 : initialOK (boxAt 29 174) (cachedGrid 29 174) base29_174 = true ∧
    basicTree 29 174 base29_174 = true := by
  have h : (initialOK (boxAt 29 174) (cachedGrid 29 174) base29_174 &&
      basicTree 29 174 base29_174) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_174 : Prepared 29 174 := Or.inr ⟨base29_174,init29_174⟩
def base29_175 : Nat := baseWord 29 175
theorem init29_175 : initialOK (boxAt 29 175) (cachedGrid 29 175) base29_175 = true ∧
    basicTree 29 175 base29_175 = true := by
  have h : (initialOK (boxAt 29 175) (cachedGrid 29 175) base29_175 &&
      basicTree 29 175 base29_175) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_175 : Prepared 29 175 := Or.inr ⟨base29_175,init29_175⟩

end Stage8Universal.D512
