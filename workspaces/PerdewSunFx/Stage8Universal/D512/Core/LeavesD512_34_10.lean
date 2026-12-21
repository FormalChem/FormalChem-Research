import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep34_160 : Prepared 34 160 := Or.inl (by decide +kernel)
theorem prep34_161 : Prepared 34 161 := Or.inl (by decide +kernel)
theorem prep34_162 : Prepared 34 162 := Or.inl (by decide +kernel)
theorem prep34_163 : Prepared 34 163 := Or.inl (by decide +kernel)
theorem prep34_164 : Prepared 34 164 := Or.inl (by decide +kernel)
theorem prep34_165 : Prepared 34 165 := Or.inl (by decide +kernel)
theorem prep34_166 : Prepared 34 166 := Or.inl (by decide +kernel)
theorem prep34_167 : Prepared 34 167 := Or.inl (by decide +kernel)
theorem prep34_168 : Prepared 34 168 := Or.inl (by decide +kernel)
theorem prep34_169 : Prepared 34 169 := Or.inl (by decide +kernel)
theorem prep34_170 : Prepared 34 170 := Or.inl (by decide +kernel)
theorem prep34_171 : Prepared 34 171 := Or.inl (by decide +kernel)
theorem prep34_172 : Prepared 34 172 := Or.inl (by decide +kernel)
def base34_173 : Nat := baseWord 34 173
theorem init34_173 : initialOK (boxAt 34 173) (cachedGrid 34 173) base34_173 = true ∧
    basicTree 34 173 base34_173 = true := by
  have h : (initialOK (boxAt 34 173) (cachedGrid 34 173) base34_173 &&
      basicTree 34 173 base34_173) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_173 : Prepared 34 173 := Or.inr ⟨base34_173,init34_173⟩
def base34_174 : Nat := baseWord 34 174
theorem init34_174 : initialOK (boxAt 34 174) (cachedGrid 34 174) base34_174 = true ∧
    basicTree 34 174 base34_174 = true := by
  have h : (initialOK (boxAt 34 174) (cachedGrid 34 174) base34_174 &&
      basicTree 34 174 base34_174) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_174 : Prepared 34 174 := Or.inr ⟨base34_174,init34_174⟩
def base34_175 : Nat := baseWord 34 175
theorem init34_175 : initialOK (boxAt 34 175) (cachedGrid 34 175) base34_175 = true ∧
    basicTree 34 175 base34_175 = true := by
  have h : (initialOK (boxAt 34 175) (cachedGrid 34 175) base34_175 &&
      basicTree 34 175 base34_175) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_175 : Prepared 34 175 := Or.inr ⟨base34_175,init34_175⟩

end Stage8Universal.D512
