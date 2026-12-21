import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep35_160 : Prepared 35 160 := Or.inl (by decide +kernel)
theorem prep35_161 : Prepared 35 161 := Or.inl (by decide +kernel)
theorem prep35_162 : Prepared 35 162 := Or.inl (by decide +kernel)
theorem prep35_163 : Prepared 35 163 := Or.inl (by decide +kernel)
theorem prep35_164 : Prepared 35 164 := Or.inl (by decide +kernel)
theorem prep35_165 : Prepared 35 165 := Or.inl (by decide +kernel)
theorem prep35_166 : Prepared 35 166 := Or.inl (by decide +kernel)
theorem prep35_167 : Prepared 35 167 := Or.inl (by decide +kernel)
theorem prep35_168 : Prepared 35 168 := Or.inl (by decide +kernel)
theorem prep35_169 : Prepared 35 169 := Or.inl (by decide +kernel)
theorem prep35_170 : Prepared 35 170 := Or.inl (by decide +kernel)
theorem prep35_171 : Prepared 35 171 := Or.inl (by decide +kernel)
theorem prep35_172 : Prepared 35 172 := Or.inl (by decide +kernel)
def base35_173 : Nat := baseWord 35 173
theorem init35_173 : initialOK (boxAt 35 173) (cachedGrid 35 173) base35_173 = true ∧
    basicTree 35 173 base35_173 = true := by
  have h : (initialOK (boxAt 35 173) (cachedGrid 35 173) base35_173 &&
      basicTree 35 173 base35_173) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 173 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_173 : Prepared 35 173 := Or.inr ⟨base35_173,init35_173⟩
def base35_174 : Nat := baseWord 35 174
theorem init35_174 : initialOK (boxAt 35 174) (cachedGrid 35 174) base35_174 = true ∧
    basicTree 35 174 base35_174 = true := by
  have h : (initialOK (boxAt 35 174) (cachedGrid 35 174) base35_174 &&
      basicTree 35 174 base35_174) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 174 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_174 : Prepared 35 174 := Or.inr ⟨base35_174,init35_174⟩
def base35_175 : Nat := baseWord 35 175
theorem init35_175 : initialOK (boxAt 35 175) (cachedGrid 35 175) base35_175 = true ∧
    basicTree 35 175 base35_175 = true := by
  have h : (initialOK (boxAt 35 175) (cachedGrid 35 175) base35_175 &&
      basicTree 35 175 base35_175) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 175 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_175 : Prepared 35 175 := Or.inr ⟨base35_175,init35_175⟩

end Stage8Universal.D512
