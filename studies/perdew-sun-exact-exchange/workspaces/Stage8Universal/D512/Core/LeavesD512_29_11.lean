import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base29_176 : Nat := baseWord 29 176
theorem init29_176 : initialOK (boxAt 29 176) (cachedGrid 29 176) base29_176 = true ∧
    basicTree 29 176 base29_176 = true := by
  have h : (initialOK (boxAt 29 176) (cachedGrid 29 176) base29_176 &&
      basicTree 29 176 base29_176) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_176 : Prepared 29 176 := Or.inr ⟨base29_176,init29_176⟩
def base29_177 : Nat := baseWord 29 177
theorem init29_177 : initialOK (boxAt 29 177) (cachedGrid 29 177) base29_177 = true ∧
    basicTree 29 177 base29_177 = true := by
  have h : (initialOK (boxAt 29 177) (cachedGrid 29 177) base29_177 &&
      basicTree 29 177 base29_177) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_177 : Prepared 29 177 := Or.inr ⟨base29_177,init29_177⟩
def base29_178 : Nat := baseWord 29 178
theorem init29_178 : initialOK (boxAt 29 178) (cachedGrid 29 178) base29_178 = true ∧
    basicTree 29 178 base29_178 = true := by
  have h : (initialOK (boxAt 29 178) (cachedGrid 29 178) base29_178 &&
      basicTree 29 178 base29_178) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_178 : Prepared 29 178 := Or.inr ⟨base29_178,init29_178⟩
def base29_179 : Nat := baseWord 29 179
theorem init29_179 : initialOK (boxAt 29 179) (cachedGrid 29 179) base29_179 = true ∧
    basicTree 29 179 base29_179 = true := by
  have h : (initialOK (boxAt 29 179) (cachedGrid 29 179) base29_179 &&
      basicTree 29 179 base29_179) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_179 : Prepared 29 179 := Or.inr ⟨base29_179,init29_179⟩
def base29_180 : Nat := baseWord 29 180
theorem init29_180 : initialOK (boxAt 29 180) (cachedGrid 29 180) base29_180 = true ∧
    basicTree 29 180 base29_180 = true := by
  have h : (initialOK (boxAt 29 180) (cachedGrid 29 180) base29_180 &&
      basicTree 29 180 base29_180) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_180 : Prepared 29 180 := Or.inr ⟨base29_180,init29_180⟩
def base29_181 : Nat := baseWord 29 181
theorem init29_181 : initialOK (boxAt 29 181) (cachedGrid 29 181) base29_181 = true ∧
    basicTree 29 181 base29_181 = true := by
  have h : (initialOK (boxAt 29 181) (cachedGrid 29 181) base29_181 &&
      basicTree 29 181 base29_181) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_181 : Prepared 29 181 := Or.inr ⟨base29_181,init29_181⟩
def base29_182 : Nat := baseWord 29 182
theorem init29_182 : initialOK (boxAt 29 182) (cachedGrid 29 182) base29_182 = true ∧
    basicTree 29 182 base29_182 = true := by
  have h : (initialOK (boxAt 29 182) (cachedGrid 29 182) base29_182 &&
      basicTree 29 182 base29_182) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_182 : Prepared 29 182 := Or.inr ⟨base29_182,init29_182⟩
def base29_183 : Nat := baseWord 29 183
theorem init29_183 : initialOK (boxAt 29 183) (cachedGrid 29 183) base29_183 = true ∧
    basicTree 29 183 base29_183 = true := by
  have h : (initialOK (boxAt 29 183) (cachedGrid 29 183) base29_183 &&
      basicTree 29 183 base29_183) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_183 : Prepared 29 183 := Or.inr ⟨base29_183,init29_183⟩
def base29_184 : Nat := baseWord 29 184
theorem init29_184 : initialOK (boxAt 29 184) (cachedGrid 29 184) base29_184 = true ∧
    basicTree 29 184 base29_184 = true := by
  have h : (initialOK (boxAt 29 184) (cachedGrid 29 184) base29_184 &&
      basicTree 29 184 base29_184) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_184 : Prepared 29 184 := Or.inr ⟨base29_184,init29_184⟩
def base29_185 : Nat := baseWord 29 185
theorem init29_185 : initialOK (boxAt 29 185) (cachedGrid 29 185) base29_185 = true ∧
    basicTree 29 185 base29_185 = true := by
  have h : (initialOK (boxAt 29 185) (cachedGrid 29 185) base29_185 &&
      basicTree 29 185 base29_185) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_185 : Prepared 29 185 := Or.inr ⟨base29_185,init29_185⟩
def base29_186 : Nat := baseWord 29 186
theorem init29_186 : initialOK (boxAt 29 186) (cachedGrid 29 186) base29_186 = true ∧
    basicTree 29 186 base29_186 = true := by
  have h : (initialOK (boxAt 29 186) (cachedGrid 29 186) base29_186 &&
      basicTree 29 186 base29_186) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_186 : Prepared 29 186 := Or.inr ⟨base29_186,init29_186⟩
def base29_187 : Nat := baseWord 29 187
theorem init29_187 : initialOK (boxAt 29 187) (cachedGrid 29 187) base29_187 = true ∧
    basicTree 29 187 base29_187 = true := by
  have h : (initialOK (boxAt 29 187) (cachedGrid 29 187) base29_187 &&
      basicTree 29 187 base29_187) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_187 : Prepared 29 187 := Or.inr ⟨base29_187,init29_187⟩
def base29_188 : Nat := baseWord 29 188
theorem init29_188 : initialOK (boxAt 29 188) (cachedGrid 29 188) base29_188 = true ∧
    basicTree 29 188 base29_188 = true := by
  have h : (initialOK (boxAt 29 188) (cachedGrid 29 188) base29_188 &&
      basicTree 29 188 base29_188) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_188 : Prepared 29 188 := Or.inr ⟨base29_188,init29_188⟩
def base29_189 : Nat := baseWord 29 189
theorem init29_189 : initialOK (boxAt 29 189) (cachedGrid 29 189) base29_189 = true ∧
    basicTree 29 189 base29_189 = true := by
  have h : (initialOK (boxAt 29 189) (cachedGrid 29 189) base29_189 &&
      basicTree 29 189 base29_189) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_189 : Prepared 29 189 := Or.inr ⟨base29_189,init29_189⟩
def base29_190 : Nat := baseWord 29 190
theorem init29_190 : initialOK (boxAt 29 190) (cachedGrid 29 190) base29_190 = true ∧
    basicTree 29 190 base29_190 = true := by
  have h : (initialOK (boxAt 29 190) (cachedGrid 29 190) base29_190 &&
      basicTree 29 190 base29_190) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_190 : Prepared 29 190 := Or.inr ⟨base29_190,init29_190⟩
def base29_191 : Nat := baseWord 29 191
theorem init29_191 : initialOK (boxAt 29 191) (cachedGrid 29 191) base29_191 = true ∧
    basicTree 29 191 base29_191 = true := by
  have h : (initialOK (boxAt 29 191) (cachedGrid 29 191) base29_191 &&
      basicTree 29 191 base29_191) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_191 : Prepared 29 191 := Or.inr ⟨base29_191,init29_191⟩

end Stage8Universal.D512
