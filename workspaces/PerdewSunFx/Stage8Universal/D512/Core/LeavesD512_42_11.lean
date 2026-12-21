import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep42_176 : Prepared 42 176 := Or.inl (by decide +kernel)
theorem prep42_177 : Prepared 42 177 := Or.inl (by decide +kernel)
theorem prep42_178 : Prepared 42 178 := Or.inl (by decide +kernel)
theorem prep42_179 : Prepared 42 179 := Or.inl (by decide +kernel)
theorem prep42_180 : Prepared 42 180 := Or.inl (by decide +kernel)
def base42_181 : Nat := baseWord 42 181
theorem init42_181 : initialOK (boxAt 42 181) (cachedGrid 42 181) base42_181 = true ∧
    basicTree 42 181 base42_181 = true := by
  have h : (initialOK (boxAt 42 181) (cachedGrid 42 181) base42_181 &&
      basicTree 42 181 base42_181) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_181 : Prepared 42 181 := Or.inr ⟨base42_181,init42_181⟩
def base42_182 : Nat := baseWord 42 182
theorem init42_182 : initialOK (boxAt 42 182) (cachedGrid 42 182) base42_182 = true ∧
    basicTree 42 182 base42_182 = true := by
  have h : (initialOK (boxAt 42 182) (cachedGrid 42 182) base42_182 &&
      basicTree 42 182 base42_182) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_182 : Prepared 42 182 := Or.inr ⟨base42_182,init42_182⟩
def base42_183 : Nat := baseWord 42 183
theorem init42_183 : initialOK (boxAt 42 183) (cachedGrid 42 183) base42_183 = true ∧
    basicTree 42 183 base42_183 = true := by
  have h : (initialOK (boxAt 42 183) (cachedGrid 42 183) base42_183 &&
      basicTree 42 183 base42_183) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_183 : Prepared 42 183 := Or.inr ⟨base42_183,init42_183⟩
def base42_184 : Nat := baseWord 42 184
theorem init42_184 : initialOK (boxAt 42 184) (cachedGrid 42 184) base42_184 = true ∧
    basicTree 42 184 base42_184 = true := by
  have h : (initialOK (boxAt 42 184) (cachedGrid 42 184) base42_184 &&
      basicTree 42 184 base42_184) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_184 : Prepared 42 184 := Or.inr ⟨base42_184,init42_184⟩
def base42_185 : Nat := baseWord 42 185
theorem init42_185 : initialOK (boxAt 42 185) (cachedGrid 42 185) base42_185 = true ∧
    basicTree 42 185 base42_185 = true := by
  have h : (initialOK (boxAt 42 185) (cachedGrid 42 185) base42_185 &&
      basicTree 42 185 base42_185) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_185 : Prepared 42 185 := Or.inr ⟨base42_185,init42_185⟩
def base42_186 : Nat := baseWord 42 186
theorem init42_186 : initialOK (boxAt 42 186) (cachedGrid 42 186) base42_186 = true ∧
    basicTree 42 186 base42_186 = true := by
  have h : (initialOK (boxAt 42 186) (cachedGrid 42 186) base42_186 &&
      basicTree 42 186 base42_186) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_186 : Prepared 42 186 := Or.inr ⟨base42_186,init42_186⟩
def base42_187 : Nat := baseWord 42 187
theorem init42_187 : initialOK (boxAt 42 187) (cachedGrid 42 187) base42_187 = true ∧
    basicTree 42 187 base42_187 = true := by
  have h : (initialOK (boxAt 42 187) (cachedGrid 42 187) base42_187 &&
      basicTree 42 187 base42_187) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_187 : Prepared 42 187 := Or.inr ⟨base42_187,init42_187⟩
def base42_188 : Nat := baseWord 42 188
theorem init42_188 : initialOK (boxAt 42 188) (cachedGrid 42 188) base42_188 = true ∧
    basicTree 42 188 base42_188 = true := by
  have h : (initialOK (boxAt 42 188) (cachedGrid 42 188) base42_188 &&
      basicTree 42 188 base42_188) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_188 : Prepared 42 188 := Or.inr ⟨base42_188,init42_188⟩
def base42_189 : Nat := baseWord 42 189
theorem init42_189 : initialOK (boxAt 42 189) (cachedGrid 42 189) base42_189 = true ∧
    basicTree 42 189 base42_189 = true := by
  have h : (initialOK (boxAt 42 189) (cachedGrid 42 189) base42_189 &&
      basicTree 42 189 base42_189) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_189 : Prepared 42 189 := Or.inr ⟨base42_189,init42_189⟩
def base42_190 : Nat := baseWord 42 190
theorem init42_190 : initialOK (boxAt 42 190) (cachedGrid 42 190) base42_190 = true ∧
    basicTree 42 190 base42_190 = true := by
  have h : (initialOK (boxAt 42 190) (cachedGrid 42 190) base42_190 &&
      basicTree 42 190 base42_190) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_190 : Prepared 42 190 := Or.inr ⟨base42_190,init42_190⟩
def base42_191 : Nat := baseWord 42 191
theorem init42_191 : initialOK (boxAt 42 191) (cachedGrid 42 191) base42_191 = true ∧
    basicTree 42 191 base42_191 = true := by
  have h : (initialOK (boxAt 42 191) (cachedGrid 42 191) base42_191 &&
      basicTree 42 191 base42_191) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_191 : Prepared 42 191 := Or.inr ⟨base42_191,init42_191⟩

end Stage8Universal.D512
