import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base31_176 : Nat := baseWord 31 176
theorem init31_176 : initialOK (boxAt 31 176) (cachedGrid 31 176) base31_176 = true ∧
    basicTree 31 176 base31_176 = true := by
  have h : (initialOK (boxAt 31 176) (cachedGrid 31 176) base31_176 &&
      basicTree 31 176 base31_176) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_176 : Prepared 31 176 := Or.inr ⟨base31_176,init31_176⟩
def base31_177 : Nat := baseWord 31 177
theorem init31_177 : initialOK (boxAt 31 177) (cachedGrid 31 177) base31_177 = true ∧
    basicTree 31 177 base31_177 = true := by
  have h : (initialOK (boxAt 31 177) (cachedGrid 31 177) base31_177 &&
      basicTree 31 177 base31_177) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_177 : Prepared 31 177 := Or.inr ⟨base31_177,init31_177⟩
def base31_178 : Nat := baseWord 31 178
theorem init31_178 : initialOK (boxAt 31 178) (cachedGrid 31 178) base31_178 = true ∧
    basicTree 31 178 base31_178 = true := by
  have h : (initialOK (boxAt 31 178) (cachedGrid 31 178) base31_178 &&
      basicTree 31 178 base31_178) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_178 : Prepared 31 178 := Or.inr ⟨base31_178,init31_178⟩
def base31_179 : Nat := baseWord 31 179
theorem init31_179 : initialOK (boxAt 31 179) (cachedGrid 31 179) base31_179 = true ∧
    basicTree 31 179 base31_179 = true := by
  have h : (initialOK (boxAt 31 179) (cachedGrid 31 179) base31_179 &&
      basicTree 31 179 base31_179) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_179 : Prepared 31 179 := Or.inr ⟨base31_179,init31_179⟩
def base31_180 : Nat := baseWord 31 180
theorem init31_180 : initialOK (boxAt 31 180) (cachedGrid 31 180) base31_180 = true ∧
    basicTree 31 180 base31_180 = true := by
  have h : (initialOK (boxAt 31 180) (cachedGrid 31 180) base31_180 &&
      basicTree 31 180 base31_180) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_180 : Prepared 31 180 := Or.inr ⟨base31_180,init31_180⟩
def base31_181 : Nat := baseWord 31 181
theorem init31_181 : initialOK (boxAt 31 181) (cachedGrid 31 181) base31_181 = true ∧
    basicTree 31 181 base31_181 = true := by
  have h : (initialOK (boxAt 31 181) (cachedGrid 31 181) base31_181 &&
      basicTree 31 181 base31_181) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_181 : Prepared 31 181 := Or.inr ⟨base31_181,init31_181⟩
def base31_182 : Nat := baseWord 31 182
theorem init31_182 : initialOK (boxAt 31 182) (cachedGrid 31 182) base31_182 = true ∧
    basicTree 31 182 base31_182 = true := by
  have h : (initialOK (boxAt 31 182) (cachedGrid 31 182) base31_182 &&
      basicTree 31 182 base31_182) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_182 : Prepared 31 182 := Or.inr ⟨base31_182,init31_182⟩
def base31_183 : Nat := baseWord 31 183
theorem init31_183 : initialOK (boxAt 31 183) (cachedGrid 31 183) base31_183 = true ∧
    basicTree 31 183 base31_183 = true := by
  have h : (initialOK (boxAt 31 183) (cachedGrid 31 183) base31_183 &&
      basicTree 31 183 base31_183) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_183 : Prepared 31 183 := Or.inr ⟨base31_183,init31_183⟩
def base31_184 : Nat := baseWord 31 184
theorem init31_184 : initialOK (boxAt 31 184) (cachedGrid 31 184) base31_184 = true ∧
    basicTree 31 184 base31_184 = true := by
  have h : (initialOK (boxAt 31 184) (cachedGrid 31 184) base31_184 &&
      basicTree 31 184 base31_184) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_184 : Prepared 31 184 := Or.inr ⟨base31_184,init31_184⟩
def base31_185 : Nat := baseWord 31 185
theorem init31_185 : initialOK (boxAt 31 185) (cachedGrid 31 185) base31_185 = true ∧
    basicTree 31 185 base31_185 = true := by
  have h : (initialOK (boxAt 31 185) (cachedGrid 31 185) base31_185 &&
      basicTree 31 185 base31_185) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_185 : Prepared 31 185 := Or.inr ⟨base31_185,init31_185⟩
def base31_186 : Nat := baseWord 31 186
theorem init31_186 : initialOK (boxAt 31 186) (cachedGrid 31 186) base31_186 = true ∧
    basicTree 31 186 base31_186 = true := by
  have h : (initialOK (boxAt 31 186) (cachedGrid 31 186) base31_186 &&
      basicTree 31 186 base31_186) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_186 : Prepared 31 186 := Or.inr ⟨base31_186,init31_186⟩
def base31_187 : Nat := baseWord 31 187
theorem init31_187 : initialOK (boxAt 31 187) (cachedGrid 31 187) base31_187 = true ∧
    basicTree 31 187 base31_187 = true := by
  have h : (initialOK (boxAt 31 187) (cachedGrid 31 187) base31_187 &&
      basicTree 31 187 base31_187) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_187 : Prepared 31 187 := Or.inr ⟨base31_187,init31_187⟩
def base31_188 : Nat := baseWord 31 188
theorem init31_188 : initialOK (boxAt 31 188) (cachedGrid 31 188) base31_188 = true ∧
    basicTree 31 188 base31_188 = true := by
  have h : (initialOK (boxAt 31 188) (cachedGrid 31 188) base31_188 &&
      basicTree 31 188 base31_188) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_188 : Prepared 31 188 := Or.inr ⟨base31_188,init31_188⟩
def base31_189 : Nat := baseWord 31 189
theorem init31_189 : initialOK (boxAt 31 189) (cachedGrid 31 189) base31_189 = true ∧
    basicTree 31 189 base31_189 = true := by
  have h : (initialOK (boxAt 31 189) (cachedGrid 31 189) base31_189 &&
      basicTree 31 189 base31_189) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_189 : Prepared 31 189 := Or.inr ⟨base31_189,init31_189⟩
def base31_190 : Nat := baseWord 31 190
theorem init31_190 : initialOK (boxAt 31 190) (cachedGrid 31 190) base31_190 = true ∧
    basicTree 31 190 base31_190 = true := by
  have h : (initialOK (boxAt 31 190) (cachedGrid 31 190) base31_190 &&
      basicTree 31 190 base31_190) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_190 : Prepared 31 190 := Or.inr ⟨base31_190,init31_190⟩
def base31_191 : Nat := baseWord 31 191
theorem init31_191 : initialOK (boxAt 31 191) (cachedGrid 31 191) base31_191 = true ∧
    basicTree 31 191 base31_191 = true := by
  have h : (initialOK (boxAt 31 191) (cachedGrid 31 191) base31_191 &&
      basicTree 31 191 base31_191) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_191 : Prepared 31 191 := Or.inr ⟨base31_191,init31_191⟩

end Stage8Universal.D512
