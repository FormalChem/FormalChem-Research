import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base27_176 : Nat := baseWord 27 176
theorem init27_176 : initialOK (boxAt 27 176) (cachedGrid 27 176) base27_176 = true ∧
    basicTree 27 176 base27_176 = true := by
  have h : (initialOK (boxAt 27 176) (cachedGrid 27 176) base27_176 &&
      basicTree 27 176 base27_176) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_176 : Prepared 27 176 := Or.inr ⟨base27_176,init27_176⟩
def base27_177 : Nat := baseWord 27 177
theorem init27_177 : initialOK (boxAt 27 177) (cachedGrid 27 177) base27_177 = true ∧
    basicTree 27 177 base27_177 = true := by
  have h : (initialOK (boxAt 27 177) (cachedGrid 27 177) base27_177 &&
      basicTree 27 177 base27_177) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_177 : Prepared 27 177 := Or.inr ⟨base27_177,init27_177⟩
def base27_178 : Nat := baseWord 27 178
theorem init27_178 : initialOK (boxAt 27 178) (cachedGrid 27 178) base27_178 = true ∧
    basicTree 27 178 base27_178 = true := by
  have h : (initialOK (boxAt 27 178) (cachedGrid 27 178) base27_178 &&
      basicTree 27 178 base27_178) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_178 : Prepared 27 178 := Or.inr ⟨base27_178,init27_178⟩
def base27_179 : Nat := baseWord 27 179
theorem init27_179 : initialOK (boxAt 27 179) (cachedGrid 27 179) base27_179 = true ∧
    basicTree 27 179 base27_179 = true := by
  have h : (initialOK (boxAt 27 179) (cachedGrid 27 179) base27_179 &&
      basicTree 27 179 base27_179) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_179 : Prepared 27 179 := Or.inr ⟨base27_179,init27_179⟩
def base27_180 : Nat := baseWord 27 180
theorem init27_180 : initialOK (boxAt 27 180) (cachedGrid 27 180) base27_180 = true ∧
    basicTree 27 180 base27_180 = true := by
  have h : (initialOK (boxAt 27 180) (cachedGrid 27 180) base27_180 &&
      basicTree 27 180 base27_180) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_180 : Prepared 27 180 := Or.inr ⟨base27_180,init27_180⟩
def base27_181 : Nat := baseWord 27 181
theorem init27_181 : initialOK (boxAt 27 181) (cachedGrid 27 181) base27_181 = true ∧
    basicTree 27 181 base27_181 = true := by
  have h : (initialOK (boxAt 27 181) (cachedGrid 27 181) base27_181 &&
      basicTree 27 181 base27_181) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_181 : Prepared 27 181 := Or.inr ⟨base27_181,init27_181⟩
def base27_182 : Nat := baseWord 27 182
theorem init27_182 : initialOK (boxAt 27 182) (cachedGrid 27 182) base27_182 = true ∧
    basicTree 27 182 base27_182 = true := by
  have h : (initialOK (boxAt 27 182) (cachedGrid 27 182) base27_182 &&
      basicTree 27 182 base27_182) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_182 : Prepared 27 182 := Or.inr ⟨base27_182,init27_182⟩
def base27_183 : Nat := baseWord 27 183
theorem init27_183 : initialOK (boxAt 27 183) (cachedGrid 27 183) base27_183 = true ∧
    basicTree 27 183 base27_183 = true := by
  have h : (initialOK (boxAt 27 183) (cachedGrid 27 183) base27_183 &&
      basicTree 27 183 base27_183) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_183 : Prepared 27 183 := Or.inr ⟨base27_183,init27_183⟩
def base27_184 : Nat := baseWord 27 184
theorem init27_184 : initialOK (boxAt 27 184) (cachedGrid 27 184) base27_184 = true ∧
    basicTree 27 184 base27_184 = true := by
  have h : (initialOK (boxAt 27 184) (cachedGrid 27 184) base27_184 &&
      basicTree 27 184 base27_184) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_184 : Prepared 27 184 := Or.inr ⟨base27_184,init27_184⟩
def base27_185 : Nat := baseWord 27 185
theorem init27_185 : initialOK (boxAt 27 185) (cachedGrid 27 185) base27_185 = true ∧
    basicTree 27 185 base27_185 = true := by
  have h : (initialOK (boxAt 27 185) (cachedGrid 27 185) base27_185 &&
      basicTree 27 185 base27_185) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_185 : Prepared 27 185 := Or.inr ⟨base27_185,init27_185⟩
def base27_186 : Nat := baseWord 27 186
theorem init27_186 : initialOK (boxAt 27 186) (cachedGrid 27 186) base27_186 = true ∧
    basicTree 27 186 base27_186 = true := by
  have h : (initialOK (boxAt 27 186) (cachedGrid 27 186) base27_186 &&
      basicTree 27 186 base27_186) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_186 : Prepared 27 186 := Or.inr ⟨base27_186,init27_186⟩
def base27_187 : Nat := baseWord 27 187
theorem init27_187 : initialOK (boxAt 27 187) (cachedGrid 27 187) base27_187 = true ∧
    basicTree 27 187 base27_187 = true := by
  have h : (initialOK (boxAt 27 187) (cachedGrid 27 187) base27_187 &&
      basicTree 27 187 base27_187) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_187 : Prepared 27 187 := Or.inr ⟨base27_187,init27_187⟩
def base27_188 : Nat := baseWord 27 188
theorem init27_188 : initialOK (boxAt 27 188) (cachedGrid 27 188) base27_188 = true ∧
    basicTree 27 188 base27_188 = true := by
  have h : (initialOK (boxAt 27 188) (cachedGrid 27 188) base27_188 &&
      basicTree 27 188 base27_188) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_188 : Prepared 27 188 := Or.inr ⟨base27_188,init27_188⟩
def base27_189 : Nat := baseWord 27 189
theorem init27_189 : initialOK (boxAt 27 189) (cachedGrid 27 189) base27_189 = true ∧
    basicTree 27 189 base27_189 = true := by
  have h : (initialOK (boxAt 27 189) (cachedGrid 27 189) base27_189 &&
      basicTree 27 189 base27_189) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_189 : Prepared 27 189 := Or.inr ⟨base27_189,init27_189⟩
def base27_190 : Nat := baseWord 27 190
theorem init27_190 : initialOK (boxAt 27 190) (cachedGrid 27 190) base27_190 = true ∧
    basicTree 27 190 base27_190 = true := by
  have h : (initialOK (boxAt 27 190) (cachedGrid 27 190) base27_190 &&
      basicTree 27 190 base27_190) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_190 : Prepared 27 190 := Or.inr ⟨base27_190,init27_190⟩
def base27_191 : Nat := baseWord 27 191
theorem init27_191 : initialOK (boxAt 27 191) (cachedGrid 27 191) base27_191 = true ∧
    basicTree 27 191 base27_191 = true := by
  have h : (initialOK (boxAt 27 191) (cachedGrid 27 191) base27_191 &&
      basicTree 27 191 base27_191) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_191 : Prepared 27 191 := Or.inr ⟨base27_191,init27_191⟩

end Stage8Universal.D512
