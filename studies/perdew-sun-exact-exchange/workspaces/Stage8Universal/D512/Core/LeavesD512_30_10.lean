import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep30_160 : Prepared 30 160 := Or.inl (by decide +kernel)
theorem prep30_161 : Prepared 30 161 := Or.inl (by decide +kernel)
theorem prep30_162 : Prepared 30 162 := Or.inl (by decide +kernel)
theorem prep30_163 : Prepared 30 163 := Or.inl (by decide +kernel)
theorem prep30_164 : Prepared 30 164 := Or.inl (by decide +kernel)
theorem prep30_165 : Prepared 30 165 := Or.inl (by decide +kernel)
theorem prep30_166 : Prepared 30 166 := Or.inl (by decide +kernel)
theorem prep30_167 : Prepared 30 167 := Or.inl (by decide +kernel)
theorem prep30_168 : Prepared 30 168 := Or.inl (by decide +kernel)
def base30_169 : Nat := baseWord 30 169
theorem init30_169 : initialOK (boxAt 30 169) (cachedGrid 30 169) base30_169 = true ∧
    basicTree 30 169 base30_169 = true := by
  have h : (initialOK (boxAt 30 169) (cachedGrid 30 169) base30_169 &&
      basicTree 30 169 base30_169) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 169 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_169 : Prepared 30 169 := Or.inr ⟨base30_169,init30_169⟩
def base30_170 : Nat := baseWord 30 170
theorem init30_170 : initialOK (boxAt 30 170) (cachedGrid 30 170) base30_170 = true ∧
    basicTree 30 170 base30_170 = true := by
  have h : (initialOK (boxAt 30 170) (cachedGrid 30 170) base30_170 &&
      basicTree 30 170 base30_170) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 170 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_170 : Prepared 30 170 := Or.inr ⟨base30_170,init30_170⟩
def base30_171 : Nat := baseWord 30 171
theorem init30_171 : initialOK (boxAt 30 171) (cachedGrid 30 171) base30_171 = true ∧
    basicTree 30 171 base30_171 = true := by
  have h : (initialOK (boxAt 30 171) (cachedGrid 30 171) base30_171 &&
      basicTree 30 171 base30_171) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 171 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_171 : Prepared 30 171 := Or.inr ⟨base30_171,init30_171⟩
def base30_172 : Nat := baseWord 30 172
theorem init30_172 : initialOK (boxAt 30 172) (cachedGrid 30 172) base30_172 = true ∧
    basicTree 30 172 base30_172 = true := by
  have h : (initialOK (boxAt 30 172) (cachedGrid 30 172) base30_172 &&
      basicTree 30 172 base30_172) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 172 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_172 : Prepared 30 172 := Or.inr ⟨base30_172,init30_172⟩
def base30_173 : Nat := baseWord 30 173
theorem init30_173 : initialOK (boxAt 30 173) (cachedGrid 30 173) base30_173 = true ∧
    basicTree 30 173 base30_173 = true := by
  have h : (initialOK (boxAt 30 173) (cachedGrid 30 173) base30_173 &&
      basicTree 30 173 base30_173) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_173 : Prepared 30 173 := Or.inr ⟨base30_173,init30_173⟩
def base30_174 : Nat := baseWord 30 174
theorem init30_174 : initialOK (boxAt 30 174) (cachedGrid 30 174) base30_174 = true ∧
    basicTree 30 174 base30_174 = true := by
  have h : (initialOK (boxAt 30 174) (cachedGrid 30 174) base30_174 &&
      basicTree 30 174 base30_174) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_174 : Prepared 30 174 := Or.inr ⟨base30_174,init30_174⟩
def base30_175 : Nat := baseWord 30 175
theorem init30_175 : initialOK (boxAt 30 175) (cachedGrid 30 175) base30_175 = true ∧
    basicTree 30 175 base30_175 = true := by
  have h : (initialOK (boxAt 30 175) (cachedGrid 30 175) base30_175 &&
      basicTree 30 175 base30_175) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_175 : Prepared 30 175 := Or.inr ⟨base30_175,init30_175⟩

end Stage8Universal.D512
