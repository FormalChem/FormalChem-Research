import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base15_176 : Nat := baseWord 15 176
theorem init15_176 : initialOK (boxAt 15 176) (cachedGrid 15 176) base15_176 = true ∧
    basicTree 15 176 base15_176 = true := by
  have h : (initialOK (boxAt 15 176) (cachedGrid 15 176) base15_176 &&
      basicTree 15 176 base15_176) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_176 : Prepared 15 176 := Or.inr ⟨base15_176,init15_176⟩
def base15_177 : Nat := baseWord 15 177
theorem init15_177 : initialOK (boxAt 15 177) (cachedGrid 15 177) base15_177 = true ∧
    basicTree 15 177 base15_177 = true := by
  have h : (initialOK (boxAt 15 177) (cachedGrid 15 177) base15_177 &&
      basicTree 15 177 base15_177) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_177 : Prepared 15 177 := Or.inr ⟨base15_177,init15_177⟩
def base15_178 : Nat := baseWord 15 178
theorem init15_178 : initialOK (boxAt 15 178) (cachedGrid 15 178) base15_178 = true ∧
    basicTree 15 178 base15_178 = true := by
  have h : (initialOK (boxAt 15 178) (cachedGrid 15 178) base15_178 &&
      basicTree 15 178 base15_178) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_178 : Prepared 15 178 := Or.inr ⟨base15_178,init15_178⟩
def base15_179 : Nat := baseWord 15 179
theorem init15_179 : initialOK (boxAt 15 179) (cachedGrid 15 179) base15_179 = true ∧
    basicTree 15 179 base15_179 = true := by
  have h : (initialOK (boxAt 15 179) (cachedGrid 15 179) base15_179 &&
      basicTree 15 179 base15_179) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_179 : Prepared 15 179 := Or.inr ⟨base15_179,init15_179⟩
def base15_180 : Nat := baseWord 15 180
theorem init15_180 : initialOK (boxAt 15 180) (cachedGrid 15 180) base15_180 = true ∧
    basicTree 15 180 base15_180 = true := by
  have h : (initialOK (boxAt 15 180) (cachedGrid 15 180) base15_180 &&
      basicTree 15 180 base15_180) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_180 : Prepared 15 180 := Or.inr ⟨base15_180,init15_180⟩
def base15_181 : Nat := baseWord 15 181
theorem init15_181 : initialOK (boxAt 15 181) (cachedGrid 15 181) base15_181 = true ∧
    basicTree 15 181 base15_181 = true := by
  have h : (initialOK (boxAt 15 181) (cachedGrid 15 181) base15_181 &&
      basicTree 15 181 base15_181) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_181 : Prepared 15 181 := Or.inr ⟨base15_181,init15_181⟩
def base15_182 : Nat := baseWord 15 182
theorem init15_182 : initialOK (boxAt 15 182) (cachedGrid 15 182) base15_182 = true ∧
    basicTree 15 182 base15_182 = true := by
  have h : (initialOK (boxAt 15 182) (cachedGrid 15 182) base15_182 &&
      basicTree 15 182 base15_182) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_182 : Prepared 15 182 := Or.inr ⟨base15_182,init15_182⟩
def base15_183 : Nat := baseWord 15 183
theorem init15_183 : initialOK (boxAt 15 183) (cachedGrid 15 183) base15_183 = true ∧
    basicTree 15 183 base15_183 = true := by
  have h : (initialOK (boxAt 15 183) (cachedGrid 15 183) base15_183 &&
      basicTree 15 183 base15_183) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_183 : Prepared 15 183 := Or.inr ⟨base15_183,init15_183⟩
def base15_184 : Nat := baseWord 15 184
theorem init15_184 : initialOK (boxAt 15 184) (cachedGrid 15 184) base15_184 = true ∧
    basicTree 15 184 base15_184 = true := by
  have h : (initialOK (boxAt 15 184) (cachedGrid 15 184) base15_184 &&
      basicTree 15 184 base15_184) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_184 : Prepared 15 184 := Or.inr ⟨base15_184,init15_184⟩
def base15_185 : Nat := baseWord 15 185
theorem init15_185 : initialOK (boxAt 15 185) (cachedGrid 15 185) base15_185 = true ∧
    basicTree 15 185 base15_185 = true := by
  have h : (initialOK (boxAt 15 185) (cachedGrid 15 185) base15_185 &&
      basicTree 15 185 base15_185) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_185 : Prepared 15 185 := Or.inr ⟨base15_185,init15_185⟩
def base15_186 : Nat := baseWord 15 186
theorem init15_186 : initialOK (boxAt 15 186) (cachedGrid 15 186) base15_186 = true ∧
    basicTree 15 186 base15_186 = true := by
  have h : (initialOK (boxAt 15 186) (cachedGrid 15 186) base15_186 &&
      basicTree 15 186 base15_186) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_186 : Prepared 15 186 := Or.inr ⟨base15_186,init15_186⟩
def base15_187 : Nat := baseWord 15 187
theorem init15_187 : initialOK (boxAt 15 187) (cachedGrid 15 187) base15_187 = true ∧
    basicTree 15 187 base15_187 = true := by
  have h : (initialOK (boxAt 15 187) (cachedGrid 15 187) base15_187 &&
      basicTree 15 187 base15_187) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_187 : Prepared 15 187 := Or.inr ⟨base15_187,init15_187⟩
def base15_188 : Nat := baseWord 15 188
theorem init15_188 : initialOK (boxAt 15 188) (cachedGrid 15 188) base15_188 = true ∧
    basicTree 15 188 base15_188 = true := by
  have h : (initialOK (boxAt 15 188) (cachedGrid 15 188) base15_188 &&
      basicTree 15 188 base15_188) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_188 : Prepared 15 188 := Or.inr ⟨base15_188,init15_188⟩
def base15_189 : Nat := baseWord 15 189
theorem init15_189 : initialOK (boxAt 15 189) (cachedGrid 15 189) base15_189 = true ∧
    basicTree 15 189 base15_189 = true := by
  have h : (initialOK (boxAt 15 189) (cachedGrid 15 189) base15_189 &&
      basicTree 15 189 base15_189) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_189 : Prepared 15 189 := Or.inr ⟨base15_189,init15_189⟩
def base15_190 : Nat := baseWord 15 190
theorem init15_190 : initialOK (boxAt 15 190) (cachedGrid 15 190) base15_190 = true ∧
    basicTree 15 190 base15_190 = true := by
  have h : (initialOK (boxAt 15 190) (cachedGrid 15 190) base15_190 &&
      basicTree 15 190 base15_190) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_190 : Prepared 15 190 := Or.inr ⟨base15_190,init15_190⟩
def base15_191 : Nat := baseWord 15 191
theorem init15_191 : initialOK (boxAt 15 191) (cachedGrid 15 191) base15_191 = true ∧
    basicTree 15 191 base15_191 = true := by
  have h : (initialOK (boxAt 15 191) (cachedGrid 15 191) base15_191 &&
      basicTree 15 191 base15_191) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_191 : Prepared 15 191 := Or.inr ⟨base15_191,init15_191⟩

end Stage8Universal.D512
