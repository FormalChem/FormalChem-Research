import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep28_160 : Prepared 28 160 := Or.inl (by decide +kernel)
theorem prep28_161 : Prepared 28 161 := Or.inl (by decide +kernel)
theorem prep28_162 : Prepared 28 162 := Or.inl (by decide +kernel)
theorem prep28_163 : Prepared 28 163 := Or.inl (by decide +kernel)
theorem prep28_164 : Prepared 28 164 := Or.inl (by decide +kernel)
theorem prep28_165 : Prepared 28 165 := Or.inl (by decide +kernel)
theorem prep28_166 : Prepared 28 166 := Or.inl (by decide +kernel)
theorem prep28_167 : Prepared 28 167 := Or.inl (by decide +kernel)
def base28_168 : Nat := baseWord 28 168
theorem init28_168 : initialOK (boxAt 28 168) (cachedGrid 28 168) base28_168 = true ∧
    basicTree 28 168 base28_168 = true := by
  have h : (initialOK (boxAt 28 168) (cachedGrid 28 168) base28_168 &&
      basicTree 28 168 base28_168) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 168 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_168 : Prepared 28 168 := Or.inr ⟨base28_168,init28_168⟩
def base28_169 : Nat := baseWord 28 169
theorem init28_169 : initialOK (boxAt 28 169) (cachedGrid 28 169) base28_169 = true ∧
    basicTree 28 169 base28_169 = true := by
  have h : (initialOK (boxAt 28 169) (cachedGrid 28 169) base28_169 &&
      basicTree 28 169 base28_169) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_169 : Prepared 28 169 := Or.inr ⟨base28_169,init28_169⟩
def base28_170 : Nat := baseWord 28 170
theorem init28_170 : initialOK (boxAt 28 170) (cachedGrid 28 170) base28_170 = true ∧
    basicTree 28 170 base28_170 = true := by
  have h : (initialOK (boxAt 28 170) (cachedGrid 28 170) base28_170 &&
      basicTree 28 170 base28_170) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_170 : Prepared 28 170 := Or.inr ⟨base28_170,init28_170⟩
def base28_171 : Nat := baseWord 28 171
theorem init28_171 : initialOK (boxAt 28 171) (cachedGrid 28 171) base28_171 = true ∧
    basicTree 28 171 base28_171 = true := by
  have h : (initialOK (boxAt 28 171) (cachedGrid 28 171) base28_171 &&
      basicTree 28 171 base28_171) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_171 : Prepared 28 171 := Or.inr ⟨base28_171,init28_171⟩
def base28_172 : Nat := baseWord 28 172
theorem init28_172 : initialOK (boxAt 28 172) (cachedGrid 28 172) base28_172 = true ∧
    basicTree 28 172 base28_172 = true := by
  have h : (initialOK (boxAt 28 172) (cachedGrid 28 172) base28_172 &&
      basicTree 28 172 base28_172) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_172 : Prepared 28 172 := Or.inr ⟨base28_172,init28_172⟩
def base28_173 : Nat := baseWord 28 173
theorem init28_173 : initialOK (boxAt 28 173) (cachedGrid 28 173) base28_173 = true ∧
    basicTree 28 173 base28_173 = true := by
  have h : (initialOK (boxAt 28 173) (cachedGrid 28 173) base28_173 &&
      basicTree 28 173 base28_173) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_173 : Prepared 28 173 := Or.inr ⟨base28_173,init28_173⟩
def base28_174 : Nat := baseWord 28 174
theorem init28_174 : initialOK (boxAt 28 174) (cachedGrid 28 174) base28_174 = true ∧
    basicTree 28 174 base28_174 = true := by
  have h : (initialOK (boxAt 28 174) (cachedGrid 28 174) base28_174 &&
      basicTree 28 174 base28_174) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_174 : Prepared 28 174 := Or.inr ⟨base28_174,init28_174⟩
def base28_175 : Nat := baseWord 28 175
theorem init28_175 : initialOK (boxAt 28 175) (cachedGrid 28 175) base28_175 = true ∧
    basicTree 28 175 base28_175 = true := by
  have h : (initialOK (boxAt 28 175) (cachedGrid 28 175) base28_175 &&
      basicTree 28 175 base28_175) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_175 : Prepared 28 175 := Or.inr ⟨base28_175,init28_175⟩

end Stage8Universal.D512
