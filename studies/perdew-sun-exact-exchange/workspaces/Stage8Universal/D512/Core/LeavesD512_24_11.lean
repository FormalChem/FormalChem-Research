import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base24_176 : Nat := baseWord 24 176
theorem init24_176 : initialOK (boxAt 24 176) (cachedGrid 24 176) base24_176 = true ∧
    basicTree 24 176 base24_176 = true := by
  have h : (initialOK (boxAt 24 176) (cachedGrid 24 176) base24_176 &&
      basicTree 24 176 base24_176) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_176 : Prepared 24 176 := Or.inr ⟨base24_176,init24_176⟩
def base24_177 : Nat := baseWord 24 177
theorem init24_177 : initialOK (boxAt 24 177) (cachedGrid 24 177) base24_177 = true ∧
    basicTree 24 177 base24_177 = true := by
  have h : (initialOK (boxAt 24 177) (cachedGrid 24 177) base24_177 &&
      basicTree 24 177 base24_177) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_177 : Prepared 24 177 := Or.inr ⟨base24_177,init24_177⟩
def base24_178 : Nat := baseWord 24 178
theorem init24_178 : initialOK (boxAt 24 178) (cachedGrid 24 178) base24_178 = true ∧
    basicTree 24 178 base24_178 = true := by
  have h : (initialOK (boxAt 24 178) (cachedGrid 24 178) base24_178 &&
      basicTree 24 178 base24_178) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_178 : Prepared 24 178 := Or.inr ⟨base24_178,init24_178⟩
def base24_179 : Nat := baseWord 24 179
theorem init24_179 : initialOK (boxAt 24 179) (cachedGrid 24 179) base24_179 = true ∧
    basicTree 24 179 base24_179 = true := by
  have h : (initialOK (boxAt 24 179) (cachedGrid 24 179) base24_179 &&
      basicTree 24 179 base24_179) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_179 : Prepared 24 179 := Or.inr ⟨base24_179,init24_179⟩
def base24_180 : Nat := baseWord 24 180
theorem init24_180 : initialOK (boxAt 24 180) (cachedGrid 24 180) base24_180 = true ∧
    basicTree 24 180 base24_180 = true := by
  have h : (initialOK (boxAt 24 180) (cachedGrid 24 180) base24_180 &&
      basicTree 24 180 base24_180) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_180 : Prepared 24 180 := Or.inr ⟨base24_180,init24_180⟩
def base24_181 : Nat := baseWord 24 181
theorem init24_181 : initialOK (boxAt 24 181) (cachedGrid 24 181) base24_181 = true ∧
    basicTree 24 181 base24_181 = true := by
  have h : (initialOK (boxAt 24 181) (cachedGrid 24 181) base24_181 &&
      basicTree 24 181 base24_181) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_181 : Prepared 24 181 := Or.inr ⟨base24_181,init24_181⟩
def base24_182 : Nat := baseWord 24 182
theorem init24_182 : initialOK (boxAt 24 182) (cachedGrid 24 182) base24_182 = true ∧
    basicTree 24 182 base24_182 = true := by
  have h : (initialOK (boxAt 24 182) (cachedGrid 24 182) base24_182 &&
      basicTree 24 182 base24_182) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_182 : Prepared 24 182 := Or.inr ⟨base24_182,init24_182⟩
def base24_183 : Nat := baseWord 24 183
theorem init24_183 : initialOK (boxAt 24 183) (cachedGrid 24 183) base24_183 = true ∧
    basicTree 24 183 base24_183 = true := by
  have h : (initialOK (boxAt 24 183) (cachedGrid 24 183) base24_183 &&
      basicTree 24 183 base24_183) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_183 : Prepared 24 183 := Or.inr ⟨base24_183,init24_183⟩
def base24_184 : Nat := baseWord 24 184
theorem init24_184 : initialOK (boxAt 24 184) (cachedGrid 24 184) base24_184 = true ∧
    basicTree 24 184 base24_184 = true := by
  have h : (initialOK (boxAt 24 184) (cachedGrid 24 184) base24_184 &&
      basicTree 24 184 base24_184) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_184 : Prepared 24 184 := Or.inr ⟨base24_184,init24_184⟩
def base24_185 : Nat := baseWord 24 185
theorem init24_185 : initialOK (boxAt 24 185) (cachedGrid 24 185) base24_185 = true ∧
    basicTree 24 185 base24_185 = true := by
  have h : (initialOK (boxAt 24 185) (cachedGrid 24 185) base24_185 &&
      basicTree 24 185 base24_185) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_185 : Prepared 24 185 := Or.inr ⟨base24_185,init24_185⟩
def base24_186 : Nat := baseWord 24 186
theorem init24_186 : initialOK (boxAt 24 186) (cachedGrid 24 186) base24_186 = true ∧
    basicTree 24 186 base24_186 = true := by
  have h : (initialOK (boxAt 24 186) (cachedGrid 24 186) base24_186 &&
      basicTree 24 186 base24_186) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_186 : Prepared 24 186 := Or.inr ⟨base24_186,init24_186⟩
def base24_187 : Nat := baseWord 24 187
theorem init24_187 : initialOK (boxAt 24 187) (cachedGrid 24 187) base24_187 = true ∧
    basicTree 24 187 base24_187 = true := by
  have h : (initialOK (boxAt 24 187) (cachedGrid 24 187) base24_187 &&
      basicTree 24 187 base24_187) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_187 : Prepared 24 187 := Or.inr ⟨base24_187,init24_187⟩
def base24_188 : Nat := baseWord 24 188
theorem init24_188 : initialOK (boxAt 24 188) (cachedGrid 24 188) base24_188 = true ∧
    basicTree 24 188 base24_188 = true := by
  have h : (initialOK (boxAt 24 188) (cachedGrid 24 188) base24_188 &&
      basicTree 24 188 base24_188) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_188 : Prepared 24 188 := Or.inr ⟨base24_188,init24_188⟩
def base24_189 : Nat := baseWord 24 189
theorem init24_189 : initialOK (boxAt 24 189) (cachedGrid 24 189) base24_189 = true ∧
    basicTree 24 189 base24_189 = true := by
  have h : (initialOK (boxAt 24 189) (cachedGrid 24 189) base24_189 &&
      basicTree 24 189 base24_189) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_189 : Prepared 24 189 := Or.inr ⟨base24_189,init24_189⟩
def base24_190 : Nat := baseWord 24 190
theorem init24_190 : initialOK (boxAt 24 190) (cachedGrid 24 190) base24_190 = true ∧
    basicTree 24 190 base24_190 = true := by
  have h : (initialOK (boxAt 24 190) (cachedGrid 24 190) base24_190 &&
      basicTree 24 190 base24_190) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_190 : Prepared 24 190 := Or.inr ⟨base24_190,init24_190⟩
def base24_191 : Nat := baseWord 24 191
theorem init24_191 : initialOK (boxAt 24 191) (cachedGrid 24 191) base24_191 = true ∧
    basicTree 24 191 base24_191 = true := by
  have h : (initialOK (boxAt 24 191) (cachedGrid 24 191) base24_191 &&
      basicTree 24 191 base24_191) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_191 : Prepared 24 191 := Or.inr ⟨base24_191,init24_191⟩

end Stage8Universal.D512
