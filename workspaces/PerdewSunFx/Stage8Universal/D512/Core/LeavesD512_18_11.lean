import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base18_176 : Nat := baseWord 18 176
theorem init18_176 : initialOK (boxAt 18 176) (cachedGrid 18 176) base18_176 = true ∧
    basicTree 18 176 base18_176 = true := by
  have h : (initialOK (boxAt 18 176) (cachedGrid 18 176) base18_176 &&
      basicTree 18 176 base18_176) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_176 : Prepared 18 176 := Or.inr ⟨base18_176,init18_176⟩
def base18_177 : Nat := baseWord 18 177
theorem init18_177 : initialOK (boxAt 18 177) (cachedGrid 18 177) base18_177 = true ∧
    basicTree 18 177 base18_177 = true := by
  have h : (initialOK (boxAt 18 177) (cachedGrid 18 177) base18_177 &&
      basicTree 18 177 base18_177) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_177 : Prepared 18 177 := Or.inr ⟨base18_177,init18_177⟩
def base18_178 : Nat := baseWord 18 178
theorem init18_178 : initialOK (boxAt 18 178) (cachedGrid 18 178) base18_178 = true ∧
    basicTree 18 178 base18_178 = true := by
  have h : (initialOK (boxAt 18 178) (cachedGrid 18 178) base18_178 &&
      basicTree 18 178 base18_178) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_178 : Prepared 18 178 := Or.inr ⟨base18_178,init18_178⟩
def base18_179 : Nat := baseWord 18 179
theorem init18_179 : initialOK (boxAt 18 179) (cachedGrid 18 179) base18_179 = true ∧
    basicTree 18 179 base18_179 = true := by
  have h : (initialOK (boxAt 18 179) (cachedGrid 18 179) base18_179 &&
      basicTree 18 179 base18_179) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_179 : Prepared 18 179 := Or.inr ⟨base18_179,init18_179⟩
def base18_180 : Nat := baseWord 18 180
theorem init18_180 : initialOK (boxAt 18 180) (cachedGrid 18 180) base18_180 = true ∧
    basicTree 18 180 base18_180 = true := by
  have h : (initialOK (boxAt 18 180) (cachedGrid 18 180) base18_180 &&
      basicTree 18 180 base18_180) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_180 : Prepared 18 180 := Or.inr ⟨base18_180,init18_180⟩
def base18_181 : Nat := baseWord 18 181
theorem init18_181 : initialOK (boxAt 18 181) (cachedGrid 18 181) base18_181 = true ∧
    basicTree 18 181 base18_181 = true := by
  have h : (initialOK (boxAt 18 181) (cachedGrid 18 181) base18_181 &&
      basicTree 18 181 base18_181) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_181 : Prepared 18 181 := Or.inr ⟨base18_181,init18_181⟩
def base18_182 : Nat := baseWord 18 182
theorem init18_182 : initialOK (boxAt 18 182) (cachedGrid 18 182) base18_182 = true ∧
    basicTree 18 182 base18_182 = true := by
  have h : (initialOK (boxAt 18 182) (cachedGrid 18 182) base18_182 &&
      basicTree 18 182 base18_182) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_182 : Prepared 18 182 := Or.inr ⟨base18_182,init18_182⟩
def base18_183 : Nat := baseWord 18 183
theorem init18_183 : initialOK (boxAt 18 183) (cachedGrid 18 183) base18_183 = true ∧
    basicTree 18 183 base18_183 = true := by
  have h : (initialOK (boxAt 18 183) (cachedGrid 18 183) base18_183 &&
      basicTree 18 183 base18_183) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_183 : Prepared 18 183 := Or.inr ⟨base18_183,init18_183⟩
def base18_184 : Nat := baseWord 18 184
theorem init18_184 : initialOK (boxAt 18 184) (cachedGrid 18 184) base18_184 = true ∧
    basicTree 18 184 base18_184 = true := by
  have h : (initialOK (boxAt 18 184) (cachedGrid 18 184) base18_184 &&
      basicTree 18 184 base18_184) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_184 : Prepared 18 184 := Or.inr ⟨base18_184,init18_184⟩
def base18_185 : Nat := baseWord 18 185
theorem init18_185 : initialOK (boxAt 18 185) (cachedGrid 18 185) base18_185 = true ∧
    basicTree 18 185 base18_185 = true := by
  have h : (initialOK (boxAt 18 185) (cachedGrid 18 185) base18_185 &&
      basicTree 18 185 base18_185) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_185 : Prepared 18 185 := Or.inr ⟨base18_185,init18_185⟩
def base18_186 : Nat := baseWord 18 186
theorem init18_186 : initialOK (boxAt 18 186) (cachedGrid 18 186) base18_186 = true ∧
    basicTree 18 186 base18_186 = true := by
  have h : (initialOK (boxAt 18 186) (cachedGrid 18 186) base18_186 &&
      basicTree 18 186 base18_186) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_186 : Prepared 18 186 := Or.inr ⟨base18_186,init18_186⟩
def base18_187 : Nat := baseWord 18 187
theorem init18_187 : initialOK (boxAt 18 187) (cachedGrid 18 187) base18_187 = true ∧
    basicTree 18 187 base18_187 = true := by
  have h : (initialOK (boxAt 18 187) (cachedGrid 18 187) base18_187 &&
      basicTree 18 187 base18_187) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_187 : Prepared 18 187 := Or.inr ⟨base18_187,init18_187⟩
def base18_188 : Nat := baseWord 18 188
theorem init18_188 : initialOK (boxAt 18 188) (cachedGrid 18 188) base18_188 = true ∧
    basicTree 18 188 base18_188 = true := by
  have h : (initialOK (boxAt 18 188) (cachedGrid 18 188) base18_188 &&
      basicTree 18 188 base18_188) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_188 : Prepared 18 188 := Or.inr ⟨base18_188,init18_188⟩
def base18_189 : Nat := baseWord 18 189
theorem init18_189 : initialOK (boxAt 18 189) (cachedGrid 18 189) base18_189 = true ∧
    basicTree 18 189 base18_189 = true := by
  have h : (initialOK (boxAt 18 189) (cachedGrid 18 189) base18_189 &&
      basicTree 18 189 base18_189) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_189 : Prepared 18 189 := Or.inr ⟨base18_189,init18_189⟩
def base18_190 : Nat := baseWord 18 190
theorem init18_190 : initialOK (boxAt 18 190) (cachedGrid 18 190) base18_190 = true ∧
    basicTree 18 190 base18_190 = true := by
  have h : (initialOK (boxAt 18 190) (cachedGrid 18 190) base18_190 &&
      basicTree 18 190 base18_190) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_190 : Prepared 18 190 := Or.inr ⟨base18_190,init18_190⟩
def base18_191 : Nat := baseWord 18 191
theorem init18_191 : initialOK (boxAt 18 191) (cachedGrid 18 191) base18_191 = true ∧
    basicTree 18 191 base18_191 = true := by
  have h : (initialOK (boxAt 18 191) (cachedGrid 18 191) base18_191 &&
      basicTree 18 191 base18_191) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_191 : Prepared 18 191 := Or.inr ⟨base18_191,init18_191⟩

end Stage8Universal.D512
