import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base25_176 : Nat := baseWord 25 176
theorem init25_176 : initialOK (boxAt 25 176) (cachedGrid 25 176) base25_176 = true ∧
    basicTree 25 176 base25_176 = true := by
  have h : (initialOK (boxAt 25 176) (cachedGrid 25 176) base25_176 &&
      basicTree 25 176 base25_176) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_176 : Prepared 25 176 := Or.inr ⟨base25_176,init25_176⟩
def base25_177 : Nat := baseWord 25 177
theorem init25_177 : initialOK (boxAt 25 177) (cachedGrid 25 177) base25_177 = true ∧
    basicTree 25 177 base25_177 = true := by
  have h : (initialOK (boxAt 25 177) (cachedGrid 25 177) base25_177 &&
      basicTree 25 177 base25_177) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_177 : Prepared 25 177 := Or.inr ⟨base25_177,init25_177⟩
def base25_178 : Nat := baseWord 25 178
theorem init25_178 : initialOK (boxAt 25 178) (cachedGrid 25 178) base25_178 = true ∧
    basicTree 25 178 base25_178 = true := by
  have h : (initialOK (boxAt 25 178) (cachedGrid 25 178) base25_178 &&
      basicTree 25 178 base25_178) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_178 : Prepared 25 178 := Or.inr ⟨base25_178,init25_178⟩
def base25_179 : Nat := baseWord 25 179
theorem init25_179 : initialOK (boxAt 25 179) (cachedGrid 25 179) base25_179 = true ∧
    basicTree 25 179 base25_179 = true := by
  have h : (initialOK (boxAt 25 179) (cachedGrid 25 179) base25_179 &&
      basicTree 25 179 base25_179) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_179 : Prepared 25 179 := Or.inr ⟨base25_179,init25_179⟩
def base25_180 : Nat := baseWord 25 180
theorem init25_180 : initialOK (boxAt 25 180) (cachedGrid 25 180) base25_180 = true ∧
    basicTree 25 180 base25_180 = true := by
  have h : (initialOK (boxAt 25 180) (cachedGrid 25 180) base25_180 &&
      basicTree 25 180 base25_180) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_180 : Prepared 25 180 := Or.inr ⟨base25_180,init25_180⟩
def base25_181 : Nat := baseWord 25 181
theorem init25_181 : initialOK (boxAt 25 181) (cachedGrid 25 181) base25_181 = true ∧
    basicTree 25 181 base25_181 = true := by
  have h : (initialOK (boxAt 25 181) (cachedGrid 25 181) base25_181 &&
      basicTree 25 181 base25_181) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_181 : Prepared 25 181 := Or.inr ⟨base25_181,init25_181⟩
def base25_182 : Nat := baseWord 25 182
theorem init25_182 : initialOK (boxAt 25 182) (cachedGrid 25 182) base25_182 = true ∧
    basicTree 25 182 base25_182 = true := by
  have h : (initialOK (boxAt 25 182) (cachedGrid 25 182) base25_182 &&
      basicTree 25 182 base25_182) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_182 : Prepared 25 182 := Or.inr ⟨base25_182,init25_182⟩
def base25_183 : Nat := baseWord 25 183
theorem init25_183 : initialOK (boxAt 25 183) (cachedGrid 25 183) base25_183 = true ∧
    basicTree 25 183 base25_183 = true := by
  have h : (initialOK (boxAt 25 183) (cachedGrid 25 183) base25_183 &&
      basicTree 25 183 base25_183) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_183 : Prepared 25 183 := Or.inr ⟨base25_183,init25_183⟩
def base25_184 : Nat := baseWord 25 184
theorem init25_184 : initialOK (boxAt 25 184) (cachedGrid 25 184) base25_184 = true ∧
    basicTree 25 184 base25_184 = true := by
  have h : (initialOK (boxAt 25 184) (cachedGrid 25 184) base25_184 &&
      basicTree 25 184 base25_184) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_184 : Prepared 25 184 := Or.inr ⟨base25_184,init25_184⟩
def base25_185 : Nat := baseWord 25 185
theorem init25_185 : initialOK (boxAt 25 185) (cachedGrid 25 185) base25_185 = true ∧
    basicTree 25 185 base25_185 = true := by
  have h : (initialOK (boxAt 25 185) (cachedGrid 25 185) base25_185 &&
      basicTree 25 185 base25_185) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_185 : Prepared 25 185 := Or.inr ⟨base25_185,init25_185⟩
def base25_186 : Nat := baseWord 25 186
theorem init25_186 : initialOK (boxAt 25 186) (cachedGrid 25 186) base25_186 = true ∧
    basicTree 25 186 base25_186 = true := by
  have h : (initialOK (boxAt 25 186) (cachedGrid 25 186) base25_186 &&
      basicTree 25 186 base25_186) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_186 : Prepared 25 186 := Or.inr ⟨base25_186,init25_186⟩
def base25_187 : Nat := baseWord 25 187
theorem init25_187 : initialOK (boxAt 25 187) (cachedGrid 25 187) base25_187 = true ∧
    basicTree 25 187 base25_187 = true := by
  have h : (initialOK (boxAt 25 187) (cachedGrid 25 187) base25_187 &&
      basicTree 25 187 base25_187) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_187 : Prepared 25 187 := Or.inr ⟨base25_187,init25_187⟩
def base25_188 : Nat := baseWord 25 188
theorem init25_188 : initialOK (boxAt 25 188) (cachedGrid 25 188) base25_188 = true ∧
    basicTree 25 188 base25_188 = true := by
  have h : (initialOK (boxAt 25 188) (cachedGrid 25 188) base25_188 &&
      basicTree 25 188 base25_188) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_188 : Prepared 25 188 := Or.inr ⟨base25_188,init25_188⟩
def base25_189 : Nat := baseWord 25 189
theorem init25_189 : initialOK (boxAt 25 189) (cachedGrid 25 189) base25_189 = true ∧
    basicTree 25 189 base25_189 = true := by
  have h : (initialOK (boxAt 25 189) (cachedGrid 25 189) base25_189 &&
      basicTree 25 189 base25_189) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_189 : Prepared 25 189 := Or.inr ⟨base25_189,init25_189⟩
def base25_190 : Nat := baseWord 25 190
theorem init25_190 : initialOK (boxAt 25 190) (cachedGrid 25 190) base25_190 = true ∧
    basicTree 25 190 base25_190 = true := by
  have h : (initialOK (boxAt 25 190) (cachedGrid 25 190) base25_190 &&
      basicTree 25 190 base25_190) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_190 : Prepared 25 190 := Or.inr ⟨base25_190,init25_190⟩
def base25_191 : Nat := baseWord 25 191
theorem init25_191 : initialOK (boxAt 25 191) (cachedGrid 25 191) base25_191 = true ∧
    basicTree 25 191 base25_191 = true := by
  have h : (initialOK (boxAt 25 191) (cachedGrid 25 191) base25_191 &&
      basicTree 25 191 base25_191) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_191 : Prepared 25 191 := Or.inr ⟨base25_191,init25_191⟩

end Stage8Universal.D512
