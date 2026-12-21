import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_176 : Nat := baseWord 1 176
theorem init1_176 : initialOK (boxAt 1 176) (cachedGrid 1 176) base1_176 = true ∧
    basicTree 1 176 base1_176 = true := by
  have h : (initialOK (boxAt 1 176) (cachedGrid 1 176) base1_176 &&
      basicTree 1 176 base1_176) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_176 : Prepared 1 176 := Or.inr ⟨base1_176,init1_176⟩
def base1_177 : Nat := baseWord 1 177
theorem init1_177 : initialOK (boxAt 1 177) (cachedGrid 1 177) base1_177 = true ∧
    basicTree 1 177 base1_177 = true := by
  have h : (initialOK (boxAt 1 177) (cachedGrid 1 177) base1_177 &&
      basicTree 1 177 base1_177) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_177 : Prepared 1 177 := Or.inr ⟨base1_177,init1_177⟩
def base1_178 : Nat := baseWord 1 178
theorem init1_178 : initialOK (boxAt 1 178) (cachedGrid 1 178) base1_178 = true ∧
    basicTree 1 178 base1_178 = true := by
  have h : (initialOK (boxAt 1 178) (cachedGrid 1 178) base1_178 &&
      basicTree 1 178 base1_178) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_178 : Prepared 1 178 := Or.inr ⟨base1_178,init1_178⟩
def base1_179 : Nat := baseWord 1 179
theorem init1_179 : initialOK (boxAt 1 179) (cachedGrid 1 179) base1_179 = true ∧
    basicTree 1 179 base1_179 = true := by
  have h : (initialOK (boxAt 1 179) (cachedGrid 1 179) base1_179 &&
      basicTree 1 179 base1_179) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_179 : Prepared 1 179 := Or.inr ⟨base1_179,init1_179⟩
def base1_180 : Nat := baseWord 1 180
theorem init1_180 : initialOK (boxAt 1 180) (cachedGrid 1 180) base1_180 = true ∧
    basicTree 1 180 base1_180 = true := by
  have h : (initialOK (boxAt 1 180) (cachedGrid 1 180) base1_180 &&
      basicTree 1 180 base1_180) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_180 : Prepared 1 180 := Or.inr ⟨base1_180,init1_180⟩
def base1_181 : Nat := baseWord 1 181
theorem init1_181 : initialOK (boxAt 1 181) (cachedGrid 1 181) base1_181 = true ∧
    basicTree 1 181 base1_181 = true := by
  have h : (initialOK (boxAt 1 181) (cachedGrid 1 181) base1_181 &&
      basicTree 1 181 base1_181) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_181 : Prepared 1 181 := Or.inr ⟨base1_181,init1_181⟩
def base1_182 : Nat := baseWord 1 182
theorem init1_182 : initialOK (boxAt 1 182) (cachedGrid 1 182) base1_182 = true ∧
    basicTree 1 182 base1_182 = true := by
  have h : (initialOK (boxAt 1 182) (cachedGrid 1 182) base1_182 &&
      basicTree 1 182 base1_182) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_182 : Prepared 1 182 := Or.inr ⟨base1_182,init1_182⟩
def base1_183 : Nat := baseWord 1 183
theorem init1_183 : initialOK (boxAt 1 183) (cachedGrid 1 183) base1_183 = true ∧
    basicTree 1 183 base1_183 = true := by
  have h : (initialOK (boxAt 1 183) (cachedGrid 1 183) base1_183 &&
      basicTree 1 183 base1_183) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_183 : Prepared 1 183 := Or.inr ⟨base1_183,init1_183⟩
def base1_184 : Nat := baseWord 1 184
theorem init1_184 : initialOK (boxAt 1 184) (cachedGrid 1 184) base1_184 = true ∧
    basicTree 1 184 base1_184 = true := by
  have h : (initialOK (boxAt 1 184) (cachedGrid 1 184) base1_184 &&
      basicTree 1 184 base1_184) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_184 : Prepared 1 184 := Or.inr ⟨base1_184,init1_184⟩
def base1_185 : Nat := baseWord 1 185
theorem init1_185 : initialOK (boxAt 1 185) (cachedGrid 1 185) base1_185 = true ∧
    basicTree 1 185 base1_185 = true := by
  have h : (initialOK (boxAt 1 185) (cachedGrid 1 185) base1_185 &&
      basicTree 1 185 base1_185) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_185 : Prepared 1 185 := Or.inr ⟨base1_185,init1_185⟩
def base1_186 : Nat := baseWord 1 186
theorem init1_186 : initialOK (boxAt 1 186) (cachedGrid 1 186) base1_186 = true ∧
    basicTree 1 186 base1_186 = true := by
  have h : (initialOK (boxAt 1 186) (cachedGrid 1 186) base1_186 &&
      basicTree 1 186 base1_186) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_186 : Prepared 1 186 := Or.inr ⟨base1_186,init1_186⟩
def base1_187 : Nat := baseWord 1 187
theorem init1_187 : initialOK (boxAt 1 187) (cachedGrid 1 187) base1_187 = true ∧
    basicTree 1 187 base1_187 = true := by
  have h : (initialOK (boxAt 1 187) (cachedGrid 1 187) base1_187 &&
      basicTree 1 187 base1_187) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_187 : Prepared 1 187 := Or.inr ⟨base1_187,init1_187⟩
def base1_188 : Nat := baseWord 1 188
theorem init1_188 : initialOK (boxAt 1 188) (cachedGrid 1 188) base1_188 = true ∧
    basicTree 1 188 base1_188 = true := by
  have h : (initialOK (boxAt 1 188) (cachedGrid 1 188) base1_188 &&
      basicTree 1 188 base1_188) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_188 : Prepared 1 188 := Or.inr ⟨base1_188,init1_188⟩
def base1_189 : Nat := baseWord 1 189
theorem init1_189 : initialOK (boxAt 1 189) (cachedGrid 1 189) base1_189 = true ∧
    basicTree 1 189 base1_189 = true := by
  have h : (initialOK (boxAt 1 189) (cachedGrid 1 189) base1_189 &&
      basicTree 1 189 base1_189) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_189 : Prepared 1 189 := Or.inr ⟨base1_189,init1_189⟩
def base1_190 : Nat := baseWord 1 190
theorem init1_190 : initialOK (boxAt 1 190) (cachedGrid 1 190) base1_190 = true ∧
    basicTree 1 190 base1_190 = true := by
  have h : (initialOK (boxAt 1 190) (cachedGrid 1 190) base1_190 &&
      basicTree 1 190 base1_190) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_190 : Prepared 1 190 := Or.inr ⟨base1_190,init1_190⟩
def base1_191 : Nat := baseWord 1 191
theorem init1_191 : initialOK (boxAt 1 191) (cachedGrid 1 191) base1_191 = true ∧
    basicTree 1 191 base1_191 = true := by
  have h : (initialOK (boxAt 1 191) (cachedGrid 1 191) base1_191 &&
      basicTree 1 191 base1_191) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_191 : Prepared 1 191 := Or.inr ⟨base1_191,init1_191⟩

end Stage8Universal.D512
