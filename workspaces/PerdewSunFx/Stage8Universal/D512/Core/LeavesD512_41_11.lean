import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep41_176 : Prepared 41 176 := Or.inl (by decide +kernel)
theorem prep41_177 : Prepared 41 177 := Or.inl (by decide +kernel)
theorem prep41_178 : Prepared 41 178 := Or.inl (by decide +kernel)
theorem prep41_179 : Prepared 41 179 := Or.inl (by decide +kernel)
def base41_180 : Nat := baseWord 41 180
theorem init41_180 : initialOK (boxAt 41 180) (cachedGrid 41 180) base41_180 = true ∧
    basicTree 41 180 base41_180 = true := by
  have h : (initialOK (boxAt 41 180) (cachedGrid 41 180) base41_180 &&
      basicTree 41 180 base41_180) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_180 : Prepared 41 180 := Or.inr ⟨base41_180,init41_180⟩
def base41_181 : Nat := baseWord 41 181
theorem init41_181 : initialOK (boxAt 41 181) (cachedGrid 41 181) base41_181 = true ∧
    basicTree 41 181 base41_181 = true := by
  have h : (initialOK (boxAt 41 181) (cachedGrid 41 181) base41_181 &&
      basicTree 41 181 base41_181) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_181 : Prepared 41 181 := Or.inr ⟨base41_181,init41_181⟩
def base41_182 : Nat := baseWord 41 182
theorem init41_182 : initialOK (boxAt 41 182) (cachedGrid 41 182) base41_182 = true ∧
    basicTree 41 182 base41_182 = true := by
  have h : (initialOK (boxAt 41 182) (cachedGrid 41 182) base41_182 &&
      basicTree 41 182 base41_182) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_182 : Prepared 41 182 := Or.inr ⟨base41_182,init41_182⟩
def base41_183 : Nat := baseWord 41 183
theorem init41_183 : initialOK (boxAt 41 183) (cachedGrid 41 183) base41_183 = true ∧
    basicTree 41 183 base41_183 = true := by
  have h : (initialOK (boxAt 41 183) (cachedGrid 41 183) base41_183 &&
      basicTree 41 183 base41_183) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_183 : Prepared 41 183 := Or.inr ⟨base41_183,init41_183⟩
def base41_184 : Nat := baseWord 41 184
theorem init41_184 : initialOK (boxAt 41 184) (cachedGrid 41 184) base41_184 = true ∧
    basicTree 41 184 base41_184 = true := by
  have h : (initialOK (boxAt 41 184) (cachedGrid 41 184) base41_184 &&
      basicTree 41 184 base41_184) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_184 : Prepared 41 184 := Or.inr ⟨base41_184,init41_184⟩
def base41_185 : Nat := baseWord 41 185
theorem init41_185 : initialOK (boxAt 41 185) (cachedGrid 41 185) base41_185 = true ∧
    basicTree 41 185 base41_185 = true := by
  have h : (initialOK (boxAt 41 185) (cachedGrid 41 185) base41_185 &&
      basicTree 41 185 base41_185) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_185 : Prepared 41 185 := Or.inr ⟨base41_185,init41_185⟩
def base41_186 : Nat := baseWord 41 186
theorem init41_186 : initialOK (boxAt 41 186) (cachedGrid 41 186) base41_186 = true ∧
    basicTree 41 186 base41_186 = true := by
  have h : (initialOK (boxAt 41 186) (cachedGrid 41 186) base41_186 &&
      basicTree 41 186 base41_186) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_186 : Prepared 41 186 := Or.inr ⟨base41_186,init41_186⟩
def base41_187 : Nat := baseWord 41 187
theorem init41_187 : initialOK (boxAt 41 187) (cachedGrid 41 187) base41_187 = true ∧
    basicTree 41 187 base41_187 = true := by
  have h : (initialOK (boxAt 41 187) (cachedGrid 41 187) base41_187 &&
      basicTree 41 187 base41_187) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_187 : Prepared 41 187 := Or.inr ⟨base41_187,init41_187⟩
def base41_188 : Nat := baseWord 41 188
theorem init41_188 : initialOK (boxAt 41 188) (cachedGrid 41 188) base41_188 = true ∧
    basicTree 41 188 base41_188 = true := by
  have h : (initialOK (boxAt 41 188) (cachedGrid 41 188) base41_188 &&
      basicTree 41 188 base41_188) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_188 : Prepared 41 188 := Or.inr ⟨base41_188,init41_188⟩
def base41_189 : Nat := baseWord 41 189
theorem init41_189 : initialOK (boxAt 41 189) (cachedGrid 41 189) base41_189 = true ∧
    basicTree 41 189 base41_189 = true := by
  have h : (initialOK (boxAt 41 189) (cachedGrid 41 189) base41_189 &&
      basicTree 41 189 base41_189) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_189 : Prepared 41 189 := Or.inr ⟨base41_189,init41_189⟩
def base41_190 : Nat := baseWord 41 190
theorem init41_190 : initialOK (boxAt 41 190) (cachedGrid 41 190) base41_190 = true ∧
    basicTree 41 190 base41_190 = true := by
  have h : (initialOK (boxAt 41 190) (cachedGrid 41 190) base41_190 &&
      basicTree 41 190 base41_190) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_190 : Prepared 41 190 := Or.inr ⟨base41_190,init41_190⟩
def base41_191 : Nat := baseWord 41 191
theorem init41_191 : initialOK (boxAt 41 191) (cachedGrid 41 191) base41_191 = true ∧
    basicTree 41 191 base41_191 = true := by
  have h : (initialOK (boxAt 41 191) (cachedGrid 41 191) base41_191 &&
      basicTree 41 191 base41_191) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_191 : Prepared 41 191 := Or.inr ⟨base41_191,init41_191⟩

end Stage8Universal.D512
