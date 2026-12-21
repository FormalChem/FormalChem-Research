import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base23_176 : Nat := baseWord 23 176
theorem init23_176 : initialOK (boxAt 23 176) (cachedGrid 23 176) base23_176 = true ∧
    basicTree 23 176 base23_176 = true := by
  have h : (initialOK (boxAt 23 176) (cachedGrid 23 176) base23_176 &&
      basicTree 23 176 base23_176) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_176 : Prepared 23 176 := Or.inr ⟨base23_176,init23_176⟩
def base23_177 : Nat := baseWord 23 177
theorem init23_177 : initialOK (boxAt 23 177) (cachedGrid 23 177) base23_177 = true ∧
    basicTree 23 177 base23_177 = true := by
  have h : (initialOK (boxAt 23 177) (cachedGrid 23 177) base23_177 &&
      basicTree 23 177 base23_177) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_177 : Prepared 23 177 := Or.inr ⟨base23_177,init23_177⟩
def base23_178 : Nat := baseWord 23 178
theorem init23_178 : initialOK (boxAt 23 178) (cachedGrid 23 178) base23_178 = true ∧
    basicTree 23 178 base23_178 = true := by
  have h : (initialOK (boxAt 23 178) (cachedGrid 23 178) base23_178 &&
      basicTree 23 178 base23_178) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_178 : Prepared 23 178 := Or.inr ⟨base23_178,init23_178⟩
def base23_179 : Nat := baseWord 23 179
theorem init23_179 : initialOK (boxAt 23 179) (cachedGrid 23 179) base23_179 = true ∧
    basicTree 23 179 base23_179 = true := by
  have h : (initialOK (boxAt 23 179) (cachedGrid 23 179) base23_179 &&
      basicTree 23 179 base23_179) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_179 : Prepared 23 179 := Or.inr ⟨base23_179,init23_179⟩
def base23_180 : Nat := baseWord 23 180
theorem init23_180 : initialOK (boxAt 23 180) (cachedGrid 23 180) base23_180 = true ∧
    basicTree 23 180 base23_180 = true := by
  have h : (initialOK (boxAt 23 180) (cachedGrid 23 180) base23_180 &&
      basicTree 23 180 base23_180) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_180 : Prepared 23 180 := Or.inr ⟨base23_180,init23_180⟩
def base23_181 : Nat := baseWord 23 181
theorem init23_181 : initialOK (boxAt 23 181) (cachedGrid 23 181) base23_181 = true ∧
    basicTree 23 181 base23_181 = true := by
  have h : (initialOK (boxAt 23 181) (cachedGrid 23 181) base23_181 &&
      basicTree 23 181 base23_181) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_181 : Prepared 23 181 := Or.inr ⟨base23_181,init23_181⟩
def base23_182 : Nat := baseWord 23 182
theorem init23_182 : initialOK (boxAt 23 182) (cachedGrid 23 182) base23_182 = true ∧
    basicTree 23 182 base23_182 = true := by
  have h : (initialOK (boxAt 23 182) (cachedGrid 23 182) base23_182 &&
      basicTree 23 182 base23_182) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_182 : Prepared 23 182 := Or.inr ⟨base23_182,init23_182⟩
def base23_183 : Nat := baseWord 23 183
theorem init23_183 : initialOK (boxAt 23 183) (cachedGrid 23 183) base23_183 = true ∧
    basicTree 23 183 base23_183 = true := by
  have h : (initialOK (boxAt 23 183) (cachedGrid 23 183) base23_183 &&
      basicTree 23 183 base23_183) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_183 : Prepared 23 183 := Or.inr ⟨base23_183,init23_183⟩
def base23_184 : Nat := baseWord 23 184
theorem init23_184 : initialOK (boxAt 23 184) (cachedGrid 23 184) base23_184 = true ∧
    basicTree 23 184 base23_184 = true := by
  have h : (initialOK (boxAt 23 184) (cachedGrid 23 184) base23_184 &&
      basicTree 23 184 base23_184) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_184 : Prepared 23 184 := Or.inr ⟨base23_184,init23_184⟩
def base23_185 : Nat := baseWord 23 185
theorem init23_185 : initialOK (boxAt 23 185) (cachedGrid 23 185) base23_185 = true ∧
    basicTree 23 185 base23_185 = true := by
  have h : (initialOK (boxAt 23 185) (cachedGrid 23 185) base23_185 &&
      basicTree 23 185 base23_185) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_185 : Prepared 23 185 := Or.inr ⟨base23_185,init23_185⟩
def base23_186 : Nat := baseWord 23 186
theorem init23_186 : initialOK (boxAt 23 186) (cachedGrid 23 186) base23_186 = true ∧
    basicTree 23 186 base23_186 = true := by
  have h : (initialOK (boxAt 23 186) (cachedGrid 23 186) base23_186 &&
      basicTree 23 186 base23_186) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_186 : Prepared 23 186 := Or.inr ⟨base23_186,init23_186⟩
def base23_187 : Nat := baseWord 23 187
theorem init23_187 : initialOK (boxAt 23 187) (cachedGrid 23 187) base23_187 = true ∧
    basicTree 23 187 base23_187 = true := by
  have h : (initialOK (boxAt 23 187) (cachedGrid 23 187) base23_187 &&
      basicTree 23 187 base23_187) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_187 : Prepared 23 187 := Or.inr ⟨base23_187,init23_187⟩
def base23_188 : Nat := baseWord 23 188
theorem init23_188 : initialOK (boxAt 23 188) (cachedGrid 23 188) base23_188 = true ∧
    basicTree 23 188 base23_188 = true := by
  have h : (initialOK (boxAt 23 188) (cachedGrid 23 188) base23_188 &&
      basicTree 23 188 base23_188) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_188 : Prepared 23 188 := Or.inr ⟨base23_188,init23_188⟩
def base23_189 : Nat := baseWord 23 189
theorem init23_189 : initialOK (boxAt 23 189) (cachedGrid 23 189) base23_189 = true ∧
    basicTree 23 189 base23_189 = true := by
  have h : (initialOK (boxAt 23 189) (cachedGrid 23 189) base23_189 &&
      basicTree 23 189 base23_189) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_189 : Prepared 23 189 := Or.inr ⟨base23_189,init23_189⟩
def base23_190 : Nat := baseWord 23 190
theorem init23_190 : initialOK (boxAt 23 190) (cachedGrid 23 190) base23_190 = true ∧
    basicTree 23 190 base23_190 = true := by
  have h : (initialOK (boxAt 23 190) (cachedGrid 23 190) base23_190 &&
      basicTree 23 190 base23_190) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_190 : Prepared 23 190 := Or.inr ⟨base23_190,init23_190⟩
def base23_191 : Nat := baseWord 23 191
theorem init23_191 : initialOK (boxAt 23 191) (cachedGrid 23 191) base23_191 = true ∧
    basicTree 23 191 base23_191 = true := by
  have h : (initialOK (boxAt 23 191) (cachedGrid 23 191) base23_191 &&
      basicTree 23 191 base23_191) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_191 : Prepared 23 191 := Or.inr ⟨base23_191,init23_191⟩

end Stage8Universal.D512
