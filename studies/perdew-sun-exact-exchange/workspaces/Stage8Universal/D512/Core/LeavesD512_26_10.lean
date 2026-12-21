import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep26_160 : Prepared 26 160 := Or.inl (by decide +kernel)
theorem prep26_161 : Prepared 26 161 := Or.inl (by decide +kernel)
theorem prep26_162 : Prepared 26 162 := Or.inl (by decide +kernel)
theorem prep26_163 : Prepared 26 163 := Or.inl (by decide +kernel)
theorem prep26_164 : Prepared 26 164 := Or.inl (by decide +kernel)
theorem prep26_165 : Prepared 26 165 := Or.inl (by decide +kernel)
theorem prep26_166 : Prepared 26 166 := Or.inl (by decide +kernel)
def base26_167 : Nat := baseWord 26 167
theorem init26_167 : initialOK (boxAt 26 167) (cachedGrid 26 167) base26_167 = true ∧
    basicTree 26 167 base26_167 = true := by
  have h : (initialOK (boxAt 26 167) (cachedGrid 26 167) base26_167 &&
      basicTree 26 167 base26_167) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 167 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_167 : Prepared 26 167 := Or.inr ⟨base26_167,init26_167⟩
def base26_168 : Nat := baseWord 26 168
theorem init26_168 : initialOK (boxAt 26 168) (cachedGrid 26 168) base26_168 = true ∧
    basicTree 26 168 base26_168 = true := by
  have h : (initialOK (boxAt 26 168) (cachedGrid 26 168) base26_168 &&
      basicTree 26 168 base26_168) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_168 : Prepared 26 168 := Or.inr ⟨base26_168,init26_168⟩
def base26_169 : Nat := baseWord 26 169
theorem init26_169 : initialOK (boxAt 26 169) (cachedGrid 26 169) base26_169 = true ∧
    basicTree 26 169 base26_169 = true := by
  have h : (initialOK (boxAt 26 169) (cachedGrid 26 169) base26_169 &&
      basicTree 26 169 base26_169) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_169 : Prepared 26 169 := Or.inr ⟨base26_169,init26_169⟩
def base26_170 : Nat := baseWord 26 170
theorem init26_170 : initialOK (boxAt 26 170) (cachedGrid 26 170) base26_170 = true ∧
    basicTree 26 170 base26_170 = true := by
  have h : (initialOK (boxAt 26 170) (cachedGrid 26 170) base26_170 &&
      basicTree 26 170 base26_170) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_170 : Prepared 26 170 := Or.inr ⟨base26_170,init26_170⟩
def base26_171 : Nat := baseWord 26 171
theorem init26_171 : initialOK (boxAt 26 171) (cachedGrid 26 171) base26_171 = true ∧
    basicTree 26 171 base26_171 = true := by
  have h : (initialOK (boxAt 26 171) (cachedGrid 26 171) base26_171 &&
      basicTree 26 171 base26_171) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_171 : Prepared 26 171 := Or.inr ⟨base26_171,init26_171⟩
def base26_172 : Nat := baseWord 26 172
theorem init26_172 : initialOK (boxAt 26 172) (cachedGrid 26 172) base26_172 = true ∧
    basicTree 26 172 base26_172 = true := by
  have h : (initialOK (boxAt 26 172) (cachedGrid 26 172) base26_172 &&
      basicTree 26 172 base26_172) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_172 : Prepared 26 172 := Or.inr ⟨base26_172,init26_172⟩
def base26_173 : Nat := baseWord 26 173
theorem init26_173 : initialOK (boxAt 26 173) (cachedGrid 26 173) base26_173 = true ∧
    basicTree 26 173 base26_173 = true := by
  have h : (initialOK (boxAt 26 173) (cachedGrid 26 173) base26_173 &&
      basicTree 26 173 base26_173) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_173 : Prepared 26 173 := Or.inr ⟨base26_173,init26_173⟩
def base26_174 : Nat := baseWord 26 174
theorem init26_174 : initialOK (boxAt 26 174) (cachedGrid 26 174) base26_174 = true ∧
    basicTree 26 174 base26_174 = true := by
  have h : (initialOK (boxAt 26 174) (cachedGrid 26 174) base26_174 &&
      basicTree 26 174 base26_174) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_174 : Prepared 26 174 := Or.inr ⟨base26_174,init26_174⟩
def base26_175 : Nat := baseWord 26 175
theorem init26_175 : initialOK (boxAt 26 175) (cachedGrid 26 175) base26_175 = true ∧
    basicTree 26 175 base26_175 = true := by
  have h : (initialOK (boxAt 26 175) (cachedGrid 26 175) base26_175 &&
      basicTree 26 175 base26_175) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_175 : Prepared 26 175 := Or.inr ⟨base26_175,init26_175⟩

end Stage8Universal.D512
