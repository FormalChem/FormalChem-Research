import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep40_176 : Prepared 40 176 := Or.inl (by decide +kernel)
theorem prep40_177 : Prepared 40 177 := Or.inl (by decide +kernel)
theorem prep40_178 : Prepared 40 178 := Or.inl (by decide +kernel)
def base40_179 : Nat := baseWord 40 179
theorem init40_179 : initialOK (boxAt 40 179) (cachedGrid 40 179) base40_179 = true ∧
    basicTree 40 179 base40_179 = true := by
  have h : (initialOK (boxAt 40 179) (cachedGrid 40 179) base40_179 &&
      basicTree 40 179 base40_179) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_179 : Prepared 40 179 := Or.inr ⟨base40_179,init40_179⟩
def base40_180 : Nat := baseWord 40 180
theorem init40_180 : initialOK (boxAt 40 180) (cachedGrid 40 180) base40_180 = true ∧
    basicTree 40 180 base40_180 = true := by
  have h : (initialOK (boxAt 40 180) (cachedGrid 40 180) base40_180 &&
      basicTree 40 180 base40_180) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_180 : Prepared 40 180 := Or.inr ⟨base40_180,init40_180⟩
def base40_181 : Nat := baseWord 40 181
theorem init40_181 : initialOK (boxAt 40 181) (cachedGrid 40 181) base40_181 = true ∧
    basicTree 40 181 base40_181 = true := by
  have h : (initialOK (boxAt 40 181) (cachedGrid 40 181) base40_181 &&
      basicTree 40 181 base40_181) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_181 : Prepared 40 181 := Or.inr ⟨base40_181,init40_181⟩
def base40_182 : Nat := baseWord 40 182
theorem init40_182 : initialOK (boxAt 40 182) (cachedGrid 40 182) base40_182 = true ∧
    basicTree 40 182 base40_182 = true := by
  have h : (initialOK (boxAt 40 182) (cachedGrid 40 182) base40_182 &&
      basicTree 40 182 base40_182) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_182 : Prepared 40 182 := Or.inr ⟨base40_182,init40_182⟩
def base40_183 : Nat := baseWord 40 183
theorem init40_183 : initialOK (boxAt 40 183) (cachedGrid 40 183) base40_183 = true ∧
    basicTree 40 183 base40_183 = true := by
  have h : (initialOK (boxAt 40 183) (cachedGrid 40 183) base40_183 &&
      basicTree 40 183 base40_183) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_183 : Prepared 40 183 := Or.inr ⟨base40_183,init40_183⟩
def base40_184 : Nat := baseWord 40 184
theorem init40_184 : initialOK (boxAt 40 184) (cachedGrid 40 184) base40_184 = true ∧
    basicTree 40 184 base40_184 = true := by
  have h : (initialOK (boxAt 40 184) (cachedGrid 40 184) base40_184 &&
      basicTree 40 184 base40_184) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_184 : Prepared 40 184 := Or.inr ⟨base40_184,init40_184⟩
def base40_185 : Nat := baseWord 40 185
theorem init40_185 : initialOK (boxAt 40 185) (cachedGrid 40 185) base40_185 = true ∧
    basicTree 40 185 base40_185 = true := by
  have h : (initialOK (boxAt 40 185) (cachedGrid 40 185) base40_185 &&
      basicTree 40 185 base40_185) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_185 : Prepared 40 185 := Or.inr ⟨base40_185,init40_185⟩
def base40_186 : Nat := baseWord 40 186
theorem init40_186 : initialOK (boxAt 40 186) (cachedGrid 40 186) base40_186 = true ∧
    basicTree 40 186 base40_186 = true := by
  have h : (initialOK (boxAt 40 186) (cachedGrid 40 186) base40_186 &&
      basicTree 40 186 base40_186) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_186 : Prepared 40 186 := Or.inr ⟨base40_186,init40_186⟩
def base40_187 : Nat := baseWord 40 187
theorem init40_187 : initialOK (boxAt 40 187) (cachedGrid 40 187) base40_187 = true ∧
    basicTree 40 187 base40_187 = true := by
  have h : (initialOK (boxAt 40 187) (cachedGrid 40 187) base40_187 &&
      basicTree 40 187 base40_187) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_187 : Prepared 40 187 := Or.inr ⟨base40_187,init40_187⟩
def base40_188 : Nat := baseWord 40 188
theorem init40_188 : initialOK (boxAt 40 188) (cachedGrid 40 188) base40_188 = true ∧
    basicTree 40 188 base40_188 = true := by
  have h : (initialOK (boxAt 40 188) (cachedGrid 40 188) base40_188 &&
      basicTree 40 188 base40_188) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_188 : Prepared 40 188 := Or.inr ⟨base40_188,init40_188⟩
def base40_189 : Nat := baseWord 40 189
theorem init40_189 : initialOK (boxAt 40 189) (cachedGrid 40 189) base40_189 = true ∧
    basicTree 40 189 base40_189 = true := by
  have h : (initialOK (boxAt 40 189) (cachedGrid 40 189) base40_189 &&
      basicTree 40 189 base40_189) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_189 : Prepared 40 189 := Or.inr ⟨base40_189,init40_189⟩
def base40_190 : Nat := baseWord 40 190
theorem init40_190 : initialOK (boxAt 40 190) (cachedGrid 40 190) base40_190 = true ∧
    basicTree 40 190 base40_190 = true := by
  have h : (initialOK (boxAt 40 190) (cachedGrid 40 190) base40_190 &&
      basicTree 40 190 base40_190) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_190 : Prepared 40 190 := Or.inr ⟨base40_190,init40_190⟩
def base40_191 : Nat := baseWord 40 191
theorem init40_191 : initialOK (boxAt 40 191) (cachedGrid 40 191) base40_191 = true ∧
    basicTree 40 191 base40_191 = true := by
  have h : (initialOK (boxAt 40 191) (cachedGrid 40 191) base40_191 &&
      basicTree 40 191 base40_191) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_191 : Prepared 40 191 := Or.inr ⟨base40_191,init40_191⟩

end Stage8Universal.D512
