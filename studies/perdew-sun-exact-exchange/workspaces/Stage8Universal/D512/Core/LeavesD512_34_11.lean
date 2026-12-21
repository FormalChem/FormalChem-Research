import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base34_176 : Nat := baseWord 34 176
theorem init34_176 : initialOK (boxAt 34 176) (cachedGrid 34 176) base34_176 = true ∧
    basicTree 34 176 base34_176 = true := by
  have h : (initialOK (boxAt 34 176) (cachedGrid 34 176) base34_176 &&
      basicTree 34 176 base34_176) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_176 : Prepared 34 176 := Or.inr ⟨base34_176,init34_176⟩
def base34_177 : Nat := baseWord 34 177
theorem init34_177 : initialOK (boxAt 34 177) (cachedGrid 34 177) base34_177 = true ∧
    basicTree 34 177 base34_177 = true := by
  have h : (initialOK (boxAt 34 177) (cachedGrid 34 177) base34_177 &&
      basicTree 34 177 base34_177) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_177 : Prepared 34 177 := Or.inr ⟨base34_177,init34_177⟩
def base34_178 : Nat := baseWord 34 178
theorem init34_178 : initialOK (boxAt 34 178) (cachedGrid 34 178) base34_178 = true ∧
    basicTree 34 178 base34_178 = true := by
  have h : (initialOK (boxAt 34 178) (cachedGrid 34 178) base34_178 &&
      basicTree 34 178 base34_178) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_178 : Prepared 34 178 := Or.inr ⟨base34_178,init34_178⟩
def base34_179 : Nat := baseWord 34 179
theorem init34_179 : initialOK (boxAt 34 179) (cachedGrid 34 179) base34_179 = true ∧
    basicTree 34 179 base34_179 = true := by
  have h : (initialOK (boxAt 34 179) (cachedGrid 34 179) base34_179 &&
      basicTree 34 179 base34_179) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_179 : Prepared 34 179 := Or.inr ⟨base34_179,init34_179⟩
def base34_180 : Nat := baseWord 34 180
theorem init34_180 : initialOK (boxAt 34 180) (cachedGrid 34 180) base34_180 = true ∧
    basicTree 34 180 base34_180 = true := by
  have h : (initialOK (boxAt 34 180) (cachedGrid 34 180) base34_180 &&
      basicTree 34 180 base34_180) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_180 : Prepared 34 180 := Or.inr ⟨base34_180,init34_180⟩
def base34_181 : Nat := baseWord 34 181
theorem init34_181 : initialOK (boxAt 34 181) (cachedGrid 34 181) base34_181 = true ∧
    basicTree 34 181 base34_181 = true := by
  have h : (initialOK (boxAt 34 181) (cachedGrid 34 181) base34_181 &&
      basicTree 34 181 base34_181) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_181 : Prepared 34 181 := Or.inr ⟨base34_181,init34_181⟩
def base34_182 : Nat := baseWord 34 182
theorem init34_182 : initialOK (boxAt 34 182) (cachedGrid 34 182) base34_182 = true ∧
    basicTree 34 182 base34_182 = true := by
  have h : (initialOK (boxAt 34 182) (cachedGrid 34 182) base34_182 &&
      basicTree 34 182 base34_182) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_182 : Prepared 34 182 := Or.inr ⟨base34_182,init34_182⟩
def base34_183 : Nat := baseWord 34 183
theorem init34_183 : initialOK (boxAt 34 183) (cachedGrid 34 183) base34_183 = true ∧
    basicTree 34 183 base34_183 = true := by
  have h : (initialOK (boxAt 34 183) (cachedGrid 34 183) base34_183 &&
      basicTree 34 183 base34_183) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_183 : Prepared 34 183 := Or.inr ⟨base34_183,init34_183⟩
def base34_184 : Nat := baseWord 34 184
theorem init34_184 : initialOK (boxAt 34 184) (cachedGrid 34 184) base34_184 = true ∧
    basicTree 34 184 base34_184 = true := by
  have h : (initialOK (boxAt 34 184) (cachedGrid 34 184) base34_184 &&
      basicTree 34 184 base34_184) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_184 : Prepared 34 184 := Or.inr ⟨base34_184,init34_184⟩
def base34_185 : Nat := baseWord 34 185
theorem init34_185 : initialOK (boxAt 34 185) (cachedGrid 34 185) base34_185 = true ∧
    basicTree 34 185 base34_185 = true := by
  have h : (initialOK (boxAt 34 185) (cachedGrid 34 185) base34_185 &&
      basicTree 34 185 base34_185) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_185 : Prepared 34 185 := Or.inr ⟨base34_185,init34_185⟩
def base34_186 : Nat := baseWord 34 186
theorem init34_186 : initialOK (boxAt 34 186) (cachedGrid 34 186) base34_186 = true ∧
    basicTree 34 186 base34_186 = true := by
  have h : (initialOK (boxAt 34 186) (cachedGrid 34 186) base34_186 &&
      basicTree 34 186 base34_186) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_186 : Prepared 34 186 := Or.inr ⟨base34_186,init34_186⟩
def base34_187 : Nat := baseWord 34 187
theorem init34_187 : initialOK (boxAt 34 187) (cachedGrid 34 187) base34_187 = true ∧
    basicTree 34 187 base34_187 = true := by
  have h : (initialOK (boxAt 34 187) (cachedGrid 34 187) base34_187 &&
      basicTree 34 187 base34_187) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_187 : Prepared 34 187 := Or.inr ⟨base34_187,init34_187⟩
def base34_188 : Nat := baseWord 34 188
theorem init34_188 : initialOK (boxAt 34 188) (cachedGrid 34 188) base34_188 = true ∧
    basicTree 34 188 base34_188 = true := by
  have h : (initialOK (boxAt 34 188) (cachedGrid 34 188) base34_188 &&
      basicTree 34 188 base34_188) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_188 : Prepared 34 188 := Or.inr ⟨base34_188,init34_188⟩
def base34_189 : Nat := baseWord 34 189
theorem init34_189 : initialOK (boxAt 34 189) (cachedGrid 34 189) base34_189 = true ∧
    basicTree 34 189 base34_189 = true := by
  have h : (initialOK (boxAt 34 189) (cachedGrid 34 189) base34_189 &&
      basicTree 34 189 base34_189) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_189 : Prepared 34 189 := Or.inr ⟨base34_189,init34_189⟩
def base34_190 : Nat := baseWord 34 190
theorem init34_190 : initialOK (boxAt 34 190) (cachedGrid 34 190) base34_190 = true ∧
    basicTree 34 190 base34_190 = true := by
  have h : (initialOK (boxAt 34 190) (cachedGrid 34 190) base34_190 &&
      basicTree 34 190 base34_190) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_190 : Prepared 34 190 := Or.inr ⟨base34_190,init34_190⟩
def base34_191 : Nat := baseWord 34 191
theorem init34_191 : initialOK (boxAt 34 191) (cachedGrid 34 191) base34_191 = true ∧
    basicTree 34 191 base34_191 = true := by
  have h : (initialOK (boxAt 34 191) (cachedGrid 34 191) base34_191 &&
      basicTree 34 191 base34_191) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_191 : Prepared 34 191 := Or.inr ⟨base34_191,init34_191⟩

end Stage8Universal.D512
