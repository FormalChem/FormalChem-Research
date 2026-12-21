import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_176 : Nat := baseWord 8 176
theorem init8_176 : initialOK (boxAt 8 176) (cachedGrid 8 176) base8_176 = true ∧
    basicTree 8 176 base8_176 = true := by
  have h : (initialOK (boxAt 8 176) (cachedGrid 8 176) base8_176 &&
      basicTree 8 176 base8_176) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_176 : Prepared 8 176 := Or.inr ⟨base8_176,init8_176⟩
def base8_177 : Nat := baseWord 8 177
theorem init8_177 : initialOK (boxAt 8 177) (cachedGrid 8 177) base8_177 = true ∧
    basicTree 8 177 base8_177 = true := by
  have h : (initialOK (boxAt 8 177) (cachedGrid 8 177) base8_177 &&
      basicTree 8 177 base8_177) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_177 : Prepared 8 177 := Or.inr ⟨base8_177,init8_177⟩
def base8_178 : Nat := baseWord 8 178
theorem init8_178 : initialOK (boxAt 8 178) (cachedGrid 8 178) base8_178 = true ∧
    basicTree 8 178 base8_178 = true := by
  have h : (initialOK (boxAt 8 178) (cachedGrid 8 178) base8_178 &&
      basicTree 8 178 base8_178) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_178 : Prepared 8 178 := Or.inr ⟨base8_178,init8_178⟩
def base8_179 : Nat := baseWord 8 179
theorem init8_179 : initialOK (boxAt 8 179) (cachedGrid 8 179) base8_179 = true ∧
    basicTree 8 179 base8_179 = true := by
  have h : (initialOK (boxAt 8 179) (cachedGrid 8 179) base8_179 &&
      basicTree 8 179 base8_179) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_179 : Prepared 8 179 := Or.inr ⟨base8_179,init8_179⟩
def base8_180 : Nat := baseWord 8 180
theorem init8_180 : initialOK (boxAt 8 180) (cachedGrid 8 180) base8_180 = true ∧
    basicTree 8 180 base8_180 = true := by
  have h : (initialOK (boxAt 8 180) (cachedGrid 8 180) base8_180 &&
      basicTree 8 180 base8_180) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_180 : Prepared 8 180 := Or.inr ⟨base8_180,init8_180⟩
def base8_181 : Nat := baseWord 8 181
theorem init8_181 : initialOK (boxAt 8 181) (cachedGrid 8 181) base8_181 = true ∧
    basicTree 8 181 base8_181 = true := by
  have h : (initialOK (boxAt 8 181) (cachedGrid 8 181) base8_181 &&
      basicTree 8 181 base8_181) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_181 : Prepared 8 181 := Or.inr ⟨base8_181,init8_181⟩
def base8_182 : Nat := baseWord 8 182
theorem init8_182 : initialOK (boxAt 8 182) (cachedGrid 8 182) base8_182 = true ∧
    basicTree 8 182 base8_182 = true := by
  have h : (initialOK (boxAt 8 182) (cachedGrid 8 182) base8_182 &&
      basicTree 8 182 base8_182) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_182 : Prepared 8 182 := Or.inr ⟨base8_182,init8_182⟩
def base8_183 : Nat := baseWord 8 183
theorem init8_183 : initialOK (boxAt 8 183) (cachedGrid 8 183) base8_183 = true ∧
    basicTree 8 183 base8_183 = true := by
  have h : (initialOK (boxAt 8 183) (cachedGrid 8 183) base8_183 &&
      basicTree 8 183 base8_183) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_183 : Prepared 8 183 := Or.inr ⟨base8_183,init8_183⟩
def base8_184 : Nat := baseWord 8 184
theorem init8_184 : initialOK (boxAt 8 184) (cachedGrid 8 184) base8_184 = true ∧
    basicTree 8 184 base8_184 = true := by
  have h : (initialOK (boxAt 8 184) (cachedGrid 8 184) base8_184 &&
      basicTree 8 184 base8_184) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_184 : Prepared 8 184 := Or.inr ⟨base8_184,init8_184⟩
def base8_185 : Nat := baseWord 8 185
theorem init8_185 : initialOK (boxAt 8 185) (cachedGrid 8 185) base8_185 = true ∧
    basicTree 8 185 base8_185 = true := by
  have h : (initialOK (boxAt 8 185) (cachedGrid 8 185) base8_185 &&
      basicTree 8 185 base8_185) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_185 : Prepared 8 185 := Or.inr ⟨base8_185,init8_185⟩
def base8_186 : Nat := baseWord 8 186
theorem init8_186 : initialOK (boxAt 8 186) (cachedGrid 8 186) base8_186 = true ∧
    basicTree 8 186 base8_186 = true := by
  have h : (initialOK (boxAt 8 186) (cachedGrid 8 186) base8_186 &&
      basicTree 8 186 base8_186) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_186 : Prepared 8 186 := Or.inr ⟨base8_186,init8_186⟩
def base8_187 : Nat := baseWord 8 187
theorem init8_187 : initialOK (boxAt 8 187) (cachedGrid 8 187) base8_187 = true ∧
    basicTree 8 187 base8_187 = true := by
  have h : (initialOK (boxAt 8 187) (cachedGrid 8 187) base8_187 &&
      basicTree 8 187 base8_187) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_187 : Prepared 8 187 := Or.inr ⟨base8_187,init8_187⟩
def base8_188 : Nat := baseWord 8 188
theorem init8_188 : initialOK (boxAt 8 188) (cachedGrid 8 188) base8_188 = true ∧
    basicTree 8 188 base8_188 = true := by
  have h : (initialOK (boxAt 8 188) (cachedGrid 8 188) base8_188 &&
      basicTree 8 188 base8_188) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_188 : Prepared 8 188 := Or.inr ⟨base8_188,init8_188⟩
def base8_189 : Nat := baseWord 8 189
theorem init8_189 : initialOK (boxAt 8 189) (cachedGrid 8 189) base8_189 = true ∧
    basicTree 8 189 base8_189 = true := by
  have h : (initialOK (boxAt 8 189) (cachedGrid 8 189) base8_189 &&
      basicTree 8 189 base8_189) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_189 : Prepared 8 189 := Or.inr ⟨base8_189,init8_189⟩
def base8_190 : Nat := baseWord 8 190
theorem init8_190 : initialOK (boxAt 8 190) (cachedGrid 8 190) base8_190 = true ∧
    basicTree 8 190 base8_190 = true := by
  have h : (initialOK (boxAt 8 190) (cachedGrid 8 190) base8_190 &&
      basicTree 8 190 base8_190) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_190 : Prepared 8 190 := Or.inr ⟨base8_190,init8_190⟩
def base8_191 : Nat := baseWord 8 191
theorem init8_191 : initialOK (boxAt 8 191) (cachedGrid 8 191) base8_191 = true ∧
    basicTree 8 191 base8_191 = true := by
  have h : (initialOK (boxAt 8 191) (cachedGrid 8 191) base8_191 &&
      basicTree 8 191 base8_191) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_191 : Prepared 8 191 := Or.inr ⟨base8_191,init8_191⟩

end Stage8Universal.D512
