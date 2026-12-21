import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base13_176 : Nat := baseWord 13 176
theorem init13_176 : initialOK (boxAt 13 176) (cachedGrid 13 176) base13_176 = true ∧
    basicTree 13 176 base13_176 = true := by
  have h : (initialOK (boxAt 13 176) (cachedGrid 13 176) base13_176 &&
      basicTree 13 176 base13_176) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_176 : Prepared 13 176 := Or.inr ⟨base13_176,init13_176⟩
def base13_177 : Nat := baseWord 13 177
theorem init13_177 : initialOK (boxAt 13 177) (cachedGrid 13 177) base13_177 = true ∧
    basicTree 13 177 base13_177 = true := by
  have h : (initialOK (boxAt 13 177) (cachedGrid 13 177) base13_177 &&
      basicTree 13 177 base13_177) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_177 : Prepared 13 177 := Or.inr ⟨base13_177,init13_177⟩
def base13_178 : Nat := baseWord 13 178
theorem init13_178 : initialOK (boxAt 13 178) (cachedGrid 13 178) base13_178 = true ∧
    basicTree 13 178 base13_178 = true := by
  have h : (initialOK (boxAt 13 178) (cachedGrid 13 178) base13_178 &&
      basicTree 13 178 base13_178) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_178 : Prepared 13 178 := Or.inr ⟨base13_178,init13_178⟩
def base13_179 : Nat := baseWord 13 179
theorem init13_179 : initialOK (boxAt 13 179) (cachedGrid 13 179) base13_179 = true ∧
    basicTree 13 179 base13_179 = true := by
  have h : (initialOK (boxAt 13 179) (cachedGrid 13 179) base13_179 &&
      basicTree 13 179 base13_179) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_179 : Prepared 13 179 := Or.inr ⟨base13_179,init13_179⟩
def base13_180 : Nat := baseWord 13 180
theorem init13_180 : initialOK (boxAt 13 180) (cachedGrid 13 180) base13_180 = true ∧
    basicTree 13 180 base13_180 = true := by
  have h : (initialOK (boxAt 13 180) (cachedGrid 13 180) base13_180 &&
      basicTree 13 180 base13_180) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_180 : Prepared 13 180 := Or.inr ⟨base13_180,init13_180⟩
def base13_181 : Nat := baseWord 13 181
theorem init13_181 : initialOK (boxAt 13 181) (cachedGrid 13 181) base13_181 = true ∧
    basicTree 13 181 base13_181 = true := by
  have h : (initialOK (boxAt 13 181) (cachedGrid 13 181) base13_181 &&
      basicTree 13 181 base13_181) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_181 : Prepared 13 181 := Or.inr ⟨base13_181,init13_181⟩
def base13_182 : Nat := baseWord 13 182
theorem init13_182 : initialOK (boxAt 13 182) (cachedGrid 13 182) base13_182 = true ∧
    basicTree 13 182 base13_182 = true := by
  have h : (initialOK (boxAt 13 182) (cachedGrid 13 182) base13_182 &&
      basicTree 13 182 base13_182) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_182 : Prepared 13 182 := Or.inr ⟨base13_182,init13_182⟩
def base13_183 : Nat := baseWord 13 183
theorem init13_183 : initialOK (boxAt 13 183) (cachedGrid 13 183) base13_183 = true ∧
    basicTree 13 183 base13_183 = true := by
  have h : (initialOK (boxAt 13 183) (cachedGrid 13 183) base13_183 &&
      basicTree 13 183 base13_183) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_183 : Prepared 13 183 := Or.inr ⟨base13_183,init13_183⟩
def base13_184 : Nat := baseWord 13 184
theorem init13_184 : initialOK (boxAt 13 184) (cachedGrid 13 184) base13_184 = true ∧
    basicTree 13 184 base13_184 = true := by
  have h : (initialOK (boxAt 13 184) (cachedGrid 13 184) base13_184 &&
      basicTree 13 184 base13_184) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_184 : Prepared 13 184 := Or.inr ⟨base13_184,init13_184⟩
def base13_185 : Nat := baseWord 13 185
theorem init13_185 : initialOK (boxAt 13 185) (cachedGrid 13 185) base13_185 = true ∧
    basicTree 13 185 base13_185 = true := by
  have h : (initialOK (boxAt 13 185) (cachedGrid 13 185) base13_185 &&
      basicTree 13 185 base13_185) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_185 : Prepared 13 185 := Or.inr ⟨base13_185,init13_185⟩
def base13_186 : Nat := baseWord 13 186
theorem init13_186 : initialOK (boxAt 13 186) (cachedGrid 13 186) base13_186 = true ∧
    basicTree 13 186 base13_186 = true := by
  have h : (initialOK (boxAt 13 186) (cachedGrid 13 186) base13_186 &&
      basicTree 13 186 base13_186) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_186 : Prepared 13 186 := Or.inr ⟨base13_186,init13_186⟩
def base13_187 : Nat := baseWord 13 187
theorem init13_187 : initialOK (boxAt 13 187) (cachedGrid 13 187) base13_187 = true ∧
    basicTree 13 187 base13_187 = true := by
  have h : (initialOK (boxAt 13 187) (cachedGrid 13 187) base13_187 &&
      basicTree 13 187 base13_187) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_187 : Prepared 13 187 := Or.inr ⟨base13_187,init13_187⟩
def base13_188 : Nat := baseWord 13 188
theorem init13_188 : initialOK (boxAt 13 188) (cachedGrid 13 188) base13_188 = true ∧
    basicTree 13 188 base13_188 = true := by
  have h : (initialOK (boxAt 13 188) (cachedGrid 13 188) base13_188 &&
      basicTree 13 188 base13_188) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_188 : Prepared 13 188 := Or.inr ⟨base13_188,init13_188⟩
def base13_189 : Nat := baseWord 13 189
theorem init13_189 : initialOK (boxAt 13 189) (cachedGrid 13 189) base13_189 = true ∧
    basicTree 13 189 base13_189 = true := by
  have h : (initialOK (boxAt 13 189) (cachedGrid 13 189) base13_189 &&
      basicTree 13 189 base13_189) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_189 : Prepared 13 189 := Or.inr ⟨base13_189,init13_189⟩
def base13_190 : Nat := baseWord 13 190
theorem init13_190 : initialOK (boxAt 13 190) (cachedGrid 13 190) base13_190 = true ∧
    basicTree 13 190 base13_190 = true := by
  have h : (initialOK (boxAt 13 190) (cachedGrid 13 190) base13_190 &&
      basicTree 13 190 base13_190) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_190 : Prepared 13 190 := Or.inr ⟨base13_190,init13_190⟩
def base13_191 : Nat := baseWord 13 191
theorem init13_191 : initialOK (boxAt 13 191) (cachedGrid 13 191) base13_191 = true ∧
    basicTree 13 191 base13_191 = true := by
  have h : (initialOK (boxAt 13 191) (cachedGrid 13 191) base13_191 &&
      basicTree 13 191 base13_191) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_191 : Prepared 13 191 := Or.inr ⟨base13_191,init13_191⟩

end Stage8Universal.D512
