import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base33_176 : Nat := baseWord 33 176
theorem init33_176 : initialOK (boxAt 33 176) (cachedGrid 33 176) base33_176 = true ∧
    basicTree 33 176 base33_176 = true := by
  have h : (initialOK (boxAt 33 176) (cachedGrid 33 176) base33_176 &&
      basicTree 33 176 base33_176) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_176 : Prepared 33 176 := Or.inr ⟨base33_176,init33_176⟩
def base33_177 : Nat := baseWord 33 177
theorem init33_177 : initialOK (boxAt 33 177) (cachedGrid 33 177) base33_177 = true ∧
    basicTree 33 177 base33_177 = true := by
  have h : (initialOK (boxAt 33 177) (cachedGrid 33 177) base33_177 &&
      basicTree 33 177 base33_177) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_177 : Prepared 33 177 := Or.inr ⟨base33_177,init33_177⟩
def base33_178 : Nat := baseWord 33 178
theorem init33_178 : initialOK (boxAt 33 178) (cachedGrid 33 178) base33_178 = true ∧
    basicTree 33 178 base33_178 = true := by
  have h : (initialOK (boxAt 33 178) (cachedGrid 33 178) base33_178 &&
      basicTree 33 178 base33_178) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_178 : Prepared 33 178 := Or.inr ⟨base33_178,init33_178⟩
def base33_179 : Nat := baseWord 33 179
theorem init33_179 : initialOK (boxAt 33 179) (cachedGrid 33 179) base33_179 = true ∧
    basicTree 33 179 base33_179 = true := by
  have h : (initialOK (boxAt 33 179) (cachedGrid 33 179) base33_179 &&
      basicTree 33 179 base33_179) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_179 : Prepared 33 179 := Or.inr ⟨base33_179,init33_179⟩
def base33_180 : Nat := baseWord 33 180
theorem init33_180 : initialOK (boxAt 33 180) (cachedGrid 33 180) base33_180 = true ∧
    basicTree 33 180 base33_180 = true := by
  have h : (initialOK (boxAt 33 180) (cachedGrid 33 180) base33_180 &&
      basicTree 33 180 base33_180) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_180 : Prepared 33 180 := Or.inr ⟨base33_180,init33_180⟩
def base33_181 : Nat := baseWord 33 181
theorem init33_181 : initialOK (boxAt 33 181) (cachedGrid 33 181) base33_181 = true ∧
    basicTree 33 181 base33_181 = true := by
  have h : (initialOK (boxAt 33 181) (cachedGrid 33 181) base33_181 &&
      basicTree 33 181 base33_181) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_181 : Prepared 33 181 := Or.inr ⟨base33_181,init33_181⟩
def base33_182 : Nat := baseWord 33 182
theorem init33_182 : initialOK (boxAt 33 182) (cachedGrid 33 182) base33_182 = true ∧
    basicTree 33 182 base33_182 = true := by
  have h : (initialOK (boxAt 33 182) (cachedGrid 33 182) base33_182 &&
      basicTree 33 182 base33_182) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_182 : Prepared 33 182 := Or.inr ⟨base33_182,init33_182⟩
def base33_183 : Nat := baseWord 33 183
theorem init33_183 : initialOK (boxAt 33 183) (cachedGrid 33 183) base33_183 = true ∧
    basicTree 33 183 base33_183 = true := by
  have h : (initialOK (boxAt 33 183) (cachedGrid 33 183) base33_183 &&
      basicTree 33 183 base33_183) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_183 : Prepared 33 183 := Or.inr ⟨base33_183,init33_183⟩
def base33_184 : Nat := baseWord 33 184
theorem init33_184 : initialOK (boxAt 33 184) (cachedGrid 33 184) base33_184 = true ∧
    basicTree 33 184 base33_184 = true := by
  have h : (initialOK (boxAt 33 184) (cachedGrid 33 184) base33_184 &&
      basicTree 33 184 base33_184) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_184 : Prepared 33 184 := Or.inr ⟨base33_184,init33_184⟩
def base33_185 : Nat := baseWord 33 185
theorem init33_185 : initialOK (boxAt 33 185) (cachedGrid 33 185) base33_185 = true ∧
    basicTree 33 185 base33_185 = true := by
  have h : (initialOK (boxAt 33 185) (cachedGrid 33 185) base33_185 &&
      basicTree 33 185 base33_185) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_185 : Prepared 33 185 := Or.inr ⟨base33_185,init33_185⟩
def base33_186 : Nat := baseWord 33 186
theorem init33_186 : initialOK (boxAt 33 186) (cachedGrid 33 186) base33_186 = true ∧
    basicTree 33 186 base33_186 = true := by
  have h : (initialOK (boxAt 33 186) (cachedGrid 33 186) base33_186 &&
      basicTree 33 186 base33_186) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_186 : Prepared 33 186 := Or.inr ⟨base33_186,init33_186⟩
def base33_187 : Nat := baseWord 33 187
theorem init33_187 : initialOK (boxAt 33 187) (cachedGrid 33 187) base33_187 = true ∧
    basicTree 33 187 base33_187 = true := by
  have h : (initialOK (boxAt 33 187) (cachedGrid 33 187) base33_187 &&
      basicTree 33 187 base33_187) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_187 : Prepared 33 187 := Or.inr ⟨base33_187,init33_187⟩
def base33_188 : Nat := baseWord 33 188
theorem init33_188 : initialOK (boxAt 33 188) (cachedGrid 33 188) base33_188 = true ∧
    basicTree 33 188 base33_188 = true := by
  have h : (initialOK (boxAt 33 188) (cachedGrid 33 188) base33_188 &&
      basicTree 33 188 base33_188) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_188 : Prepared 33 188 := Or.inr ⟨base33_188,init33_188⟩
def base33_189 : Nat := baseWord 33 189
theorem init33_189 : initialOK (boxAt 33 189) (cachedGrid 33 189) base33_189 = true ∧
    basicTree 33 189 base33_189 = true := by
  have h : (initialOK (boxAt 33 189) (cachedGrid 33 189) base33_189 &&
      basicTree 33 189 base33_189) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_189 : Prepared 33 189 := Or.inr ⟨base33_189,init33_189⟩
def base33_190 : Nat := baseWord 33 190
theorem init33_190 : initialOK (boxAt 33 190) (cachedGrid 33 190) base33_190 = true ∧
    basicTree 33 190 base33_190 = true := by
  have h : (initialOK (boxAt 33 190) (cachedGrid 33 190) base33_190 &&
      basicTree 33 190 base33_190) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_190 : Prepared 33 190 := Or.inr ⟨base33_190,init33_190⟩
def base33_191 : Nat := baseWord 33 191
theorem init33_191 : initialOK (boxAt 33 191) (cachedGrid 33 191) base33_191 = true ∧
    basicTree 33 191 base33_191 = true := by
  have h : (initialOK (boxAt 33 191) (cachedGrid 33 191) base33_191 &&
      basicTree 33 191 base33_191) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_191 : Prepared 33 191 := Or.inr ⟨base33_191,init33_191⟩

end Stage8Universal.D512
