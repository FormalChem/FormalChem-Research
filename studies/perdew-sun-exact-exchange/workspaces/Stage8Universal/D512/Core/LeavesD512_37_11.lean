import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base37_176 : Nat := baseWord 37 176
theorem init37_176 : initialOK (boxAt 37 176) (cachedGrid 37 176) base37_176 = true ∧
    basicTree 37 176 base37_176 = true := by
  have h : (initialOK (boxAt 37 176) (cachedGrid 37 176) base37_176 &&
      basicTree 37 176 base37_176) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_176 : Prepared 37 176 := Or.inr ⟨base37_176,init37_176⟩
def base37_177 : Nat := baseWord 37 177
theorem init37_177 : initialOK (boxAt 37 177) (cachedGrid 37 177) base37_177 = true ∧
    basicTree 37 177 base37_177 = true := by
  have h : (initialOK (boxAt 37 177) (cachedGrid 37 177) base37_177 &&
      basicTree 37 177 base37_177) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_177 : Prepared 37 177 := Or.inr ⟨base37_177,init37_177⟩
def base37_178 : Nat := baseWord 37 178
theorem init37_178 : initialOK (boxAt 37 178) (cachedGrid 37 178) base37_178 = true ∧
    basicTree 37 178 base37_178 = true := by
  have h : (initialOK (boxAt 37 178) (cachedGrid 37 178) base37_178 &&
      basicTree 37 178 base37_178) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_178 : Prepared 37 178 := Or.inr ⟨base37_178,init37_178⟩
def base37_179 : Nat := baseWord 37 179
theorem init37_179 : initialOK (boxAt 37 179) (cachedGrid 37 179) base37_179 = true ∧
    basicTree 37 179 base37_179 = true := by
  have h : (initialOK (boxAt 37 179) (cachedGrid 37 179) base37_179 &&
      basicTree 37 179 base37_179) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_179 : Prepared 37 179 := Or.inr ⟨base37_179,init37_179⟩
def base37_180 : Nat := baseWord 37 180
theorem init37_180 : initialOK (boxAt 37 180) (cachedGrid 37 180) base37_180 = true ∧
    basicTree 37 180 base37_180 = true := by
  have h : (initialOK (boxAt 37 180) (cachedGrid 37 180) base37_180 &&
      basicTree 37 180 base37_180) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_180 : Prepared 37 180 := Or.inr ⟨base37_180,init37_180⟩
def base37_181 : Nat := baseWord 37 181
theorem init37_181 : initialOK (boxAt 37 181) (cachedGrid 37 181) base37_181 = true ∧
    basicTree 37 181 base37_181 = true := by
  have h : (initialOK (boxAt 37 181) (cachedGrid 37 181) base37_181 &&
      basicTree 37 181 base37_181) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_181 : Prepared 37 181 := Or.inr ⟨base37_181,init37_181⟩
def base37_182 : Nat := baseWord 37 182
theorem init37_182 : initialOK (boxAt 37 182) (cachedGrid 37 182) base37_182 = true ∧
    basicTree 37 182 base37_182 = true := by
  have h : (initialOK (boxAt 37 182) (cachedGrid 37 182) base37_182 &&
      basicTree 37 182 base37_182) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_182 : Prepared 37 182 := Or.inr ⟨base37_182,init37_182⟩
def base37_183 : Nat := baseWord 37 183
theorem init37_183 : initialOK (boxAt 37 183) (cachedGrid 37 183) base37_183 = true ∧
    basicTree 37 183 base37_183 = true := by
  have h : (initialOK (boxAt 37 183) (cachedGrid 37 183) base37_183 &&
      basicTree 37 183 base37_183) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_183 : Prepared 37 183 := Or.inr ⟨base37_183,init37_183⟩
def base37_184 : Nat := baseWord 37 184
theorem init37_184 : initialOK (boxAt 37 184) (cachedGrid 37 184) base37_184 = true ∧
    basicTree 37 184 base37_184 = true := by
  have h : (initialOK (boxAt 37 184) (cachedGrid 37 184) base37_184 &&
      basicTree 37 184 base37_184) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_184 : Prepared 37 184 := Or.inr ⟨base37_184,init37_184⟩
def base37_185 : Nat := baseWord 37 185
theorem init37_185 : initialOK (boxAt 37 185) (cachedGrid 37 185) base37_185 = true ∧
    basicTree 37 185 base37_185 = true := by
  have h : (initialOK (boxAt 37 185) (cachedGrid 37 185) base37_185 &&
      basicTree 37 185 base37_185) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_185 : Prepared 37 185 := Or.inr ⟨base37_185,init37_185⟩
def base37_186 : Nat := baseWord 37 186
theorem init37_186 : initialOK (boxAt 37 186) (cachedGrid 37 186) base37_186 = true ∧
    basicTree 37 186 base37_186 = true := by
  have h : (initialOK (boxAt 37 186) (cachedGrid 37 186) base37_186 &&
      basicTree 37 186 base37_186) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_186 : Prepared 37 186 := Or.inr ⟨base37_186,init37_186⟩
def base37_187 : Nat := baseWord 37 187
theorem init37_187 : initialOK (boxAt 37 187) (cachedGrid 37 187) base37_187 = true ∧
    basicTree 37 187 base37_187 = true := by
  have h : (initialOK (boxAt 37 187) (cachedGrid 37 187) base37_187 &&
      basicTree 37 187 base37_187) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_187 : Prepared 37 187 := Or.inr ⟨base37_187,init37_187⟩
def base37_188 : Nat := baseWord 37 188
theorem init37_188 : initialOK (boxAt 37 188) (cachedGrid 37 188) base37_188 = true ∧
    basicTree 37 188 base37_188 = true := by
  have h : (initialOK (boxAt 37 188) (cachedGrid 37 188) base37_188 &&
      basicTree 37 188 base37_188) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_188 : Prepared 37 188 := Or.inr ⟨base37_188,init37_188⟩
def base37_189 : Nat := baseWord 37 189
theorem init37_189 : initialOK (boxAt 37 189) (cachedGrid 37 189) base37_189 = true ∧
    basicTree 37 189 base37_189 = true := by
  have h : (initialOK (boxAt 37 189) (cachedGrid 37 189) base37_189 &&
      basicTree 37 189 base37_189) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_189 : Prepared 37 189 := Or.inr ⟨base37_189,init37_189⟩
def base37_190 : Nat := baseWord 37 190
theorem init37_190 : initialOK (boxAt 37 190) (cachedGrid 37 190) base37_190 = true ∧
    basicTree 37 190 base37_190 = true := by
  have h : (initialOK (boxAt 37 190) (cachedGrid 37 190) base37_190 &&
      basicTree 37 190 base37_190) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_190 : Prepared 37 190 := Or.inr ⟨base37_190,init37_190⟩
def base37_191 : Nat := baseWord 37 191
theorem init37_191 : initialOK (boxAt 37 191) (cachedGrid 37 191) base37_191 = true ∧
    basicTree 37 191 base37_191 = true := by
  have h : (initialOK (boxAt 37 191) (cachedGrid 37 191) base37_191 &&
      basicTree 37 191 base37_191) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_191 : Prepared 37 191 := Or.inr ⟨base37_191,init37_191⟩

end Stage8Universal.D512
