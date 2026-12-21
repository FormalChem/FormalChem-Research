import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep45_176 : Prepared 45 176 := Or.inl (by decide +kernel)
theorem prep45_177 : Prepared 45 177 := Or.inl (by decide +kernel)
theorem prep45_178 : Prepared 45 178 := Or.inl (by decide +kernel)
theorem prep45_179 : Prepared 45 179 := Or.inl (by decide +kernel)
theorem prep45_180 : Prepared 45 180 := Or.inl (by decide +kernel)
theorem prep45_181 : Prepared 45 181 := Or.inl (by decide +kernel)
theorem prep45_182 : Prepared 45 182 := Or.inl (by decide +kernel)
theorem prep45_183 : Prepared 45 183 := Or.inl (by decide +kernel)
theorem prep45_184 : Prepared 45 184 := Or.inl (by decide +kernel)
def base45_185 : Nat := baseWord 45 185
theorem init45_185 : initialOK (boxAt 45 185) (cachedGrid 45 185) base45_185 = true ∧
    basicTree 45 185 base45_185 = true := by
  have h : (initialOK (boxAt 45 185) (cachedGrid 45 185) base45_185 &&
      basicTree 45 185 base45_185) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_185 : Prepared 45 185 := Or.inr ⟨base45_185,init45_185⟩
def base45_186 : Nat := baseWord 45 186
theorem init45_186 : initialOK (boxAt 45 186) (cachedGrid 45 186) base45_186 = true ∧
    basicTree 45 186 base45_186 = true := by
  have h : (initialOK (boxAt 45 186) (cachedGrid 45 186) base45_186 &&
      basicTree 45 186 base45_186) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_186 : Prepared 45 186 := Or.inr ⟨base45_186,init45_186⟩
def base45_187 : Nat := baseWord 45 187
theorem init45_187 : initialOK (boxAt 45 187) (cachedGrid 45 187) base45_187 = true ∧
    basicTree 45 187 base45_187 = true := by
  have h : (initialOK (boxAt 45 187) (cachedGrid 45 187) base45_187 &&
      basicTree 45 187 base45_187) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_187 : Prepared 45 187 := Or.inr ⟨base45_187,init45_187⟩
def base45_188 : Nat := baseWord 45 188
theorem init45_188 : initialOK (boxAt 45 188) (cachedGrid 45 188) base45_188 = true ∧
    basicTree 45 188 base45_188 = true := by
  have h : (initialOK (boxAt 45 188) (cachedGrid 45 188) base45_188 &&
      basicTree 45 188 base45_188) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_188 : Prepared 45 188 := Or.inr ⟨base45_188,init45_188⟩
def base45_189 : Nat := baseWord 45 189
theorem init45_189 : initialOK (boxAt 45 189) (cachedGrid 45 189) base45_189 = true ∧
    basicTree 45 189 base45_189 = true := by
  have h : (initialOK (boxAt 45 189) (cachedGrid 45 189) base45_189 &&
      basicTree 45 189 base45_189) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_189 : Prepared 45 189 := Or.inr ⟨base45_189,init45_189⟩
def base45_190 : Nat := baseWord 45 190
theorem init45_190 : initialOK (boxAt 45 190) (cachedGrid 45 190) base45_190 = true ∧
    basicTree 45 190 base45_190 = true := by
  have h : (initialOK (boxAt 45 190) (cachedGrid 45 190) base45_190 &&
      basicTree 45 190 base45_190) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_190 : Prepared 45 190 := Or.inr ⟨base45_190,init45_190⟩
def base45_191 : Nat := baseWord 45 191
theorem init45_191 : initialOK (boxAt 45 191) (cachedGrid 45 191) base45_191 = true ∧
    basicTree 45 191 base45_191 = true := by
  have h : (initialOK (boxAt 45 191) (cachedGrid 45 191) base45_191 &&
      basicTree 45 191 base45_191) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_191 : Prepared 45 191 := Or.inr ⟨base45_191,init45_191⟩

end Stage8Universal.D512
