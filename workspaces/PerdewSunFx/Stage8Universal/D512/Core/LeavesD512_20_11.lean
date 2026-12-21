import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base20_176 : Nat := baseWord 20 176
theorem init20_176 : initialOK (boxAt 20 176) (cachedGrid 20 176) base20_176 = true ∧
    basicTree 20 176 base20_176 = true := by
  have h : (initialOK (boxAt 20 176) (cachedGrid 20 176) base20_176 &&
      basicTree 20 176 base20_176) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_176 : Prepared 20 176 := Or.inr ⟨base20_176,init20_176⟩
def base20_177 : Nat := baseWord 20 177
theorem init20_177 : initialOK (boxAt 20 177) (cachedGrid 20 177) base20_177 = true ∧
    basicTree 20 177 base20_177 = true := by
  have h : (initialOK (boxAt 20 177) (cachedGrid 20 177) base20_177 &&
      basicTree 20 177 base20_177) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_177 : Prepared 20 177 := Or.inr ⟨base20_177,init20_177⟩
def base20_178 : Nat := baseWord 20 178
theorem init20_178 : initialOK (boxAt 20 178) (cachedGrid 20 178) base20_178 = true ∧
    basicTree 20 178 base20_178 = true := by
  have h : (initialOK (boxAt 20 178) (cachedGrid 20 178) base20_178 &&
      basicTree 20 178 base20_178) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_178 : Prepared 20 178 := Or.inr ⟨base20_178,init20_178⟩
def base20_179 : Nat := baseWord 20 179
theorem init20_179 : initialOK (boxAt 20 179) (cachedGrid 20 179) base20_179 = true ∧
    basicTree 20 179 base20_179 = true := by
  have h : (initialOK (boxAt 20 179) (cachedGrid 20 179) base20_179 &&
      basicTree 20 179 base20_179) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_179 : Prepared 20 179 := Or.inr ⟨base20_179,init20_179⟩
def base20_180 : Nat := baseWord 20 180
theorem init20_180 : initialOK (boxAt 20 180) (cachedGrid 20 180) base20_180 = true ∧
    basicTree 20 180 base20_180 = true := by
  have h : (initialOK (boxAt 20 180) (cachedGrid 20 180) base20_180 &&
      basicTree 20 180 base20_180) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_180 : Prepared 20 180 := Or.inr ⟨base20_180,init20_180⟩
def base20_181 : Nat := baseWord 20 181
theorem init20_181 : initialOK (boxAt 20 181) (cachedGrid 20 181) base20_181 = true ∧
    basicTree 20 181 base20_181 = true := by
  have h : (initialOK (boxAt 20 181) (cachedGrid 20 181) base20_181 &&
      basicTree 20 181 base20_181) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_181 : Prepared 20 181 := Or.inr ⟨base20_181,init20_181⟩
def base20_182 : Nat := baseWord 20 182
theorem init20_182 : initialOK (boxAt 20 182) (cachedGrid 20 182) base20_182 = true ∧
    basicTree 20 182 base20_182 = true := by
  have h : (initialOK (boxAt 20 182) (cachedGrid 20 182) base20_182 &&
      basicTree 20 182 base20_182) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_182 : Prepared 20 182 := Or.inr ⟨base20_182,init20_182⟩
def base20_183 : Nat := baseWord 20 183
theorem init20_183 : initialOK (boxAt 20 183) (cachedGrid 20 183) base20_183 = true ∧
    basicTree 20 183 base20_183 = true := by
  have h : (initialOK (boxAt 20 183) (cachedGrid 20 183) base20_183 &&
      basicTree 20 183 base20_183) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_183 : Prepared 20 183 := Or.inr ⟨base20_183,init20_183⟩
def base20_184 : Nat := baseWord 20 184
theorem init20_184 : initialOK (boxAt 20 184) (cachedGrid 20 184) base20_184 = true ∧
    basicTree 20 184 base20_184 = true := by
  have h : (initialOK (boxAt 20 184) (cachedGrid 20 184) base20_184 &&
      basicTree 20 184 base20_184) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_184 : Prepared 20 184 := Or.inr ⟨base20_184,init20_184⟩
def base20_185 : Nat := baseWord 20 185
theorem init20_185 : initialOK (boxAt 20 185) (cachedGrid 20 185) base20_185 = true ∧
    basicTree 20 185 base20_185 = true := by
  have h : (initialOK (boxAt 20 185) (cachedGrid 20 185) base20_185 &&
      basicTree 20 185 base20_185) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_185 : Prepared 20 185 := Or.inr ⟨base20_185,init20_185⟩
def base20_186 : Nat := baseWord 20 186
theorem init20_186 : initialOK (boxAt 20 186) (cachedGrid 20 186) base20_186 = true ∧
    basicTree 20 186 base20_186 = true := by
  have h : (initialOK (boxAt 20 186) (cachedGrid 20 186) base20_186 &&
      basicTree 20 186 base20_186) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_186 : Prepared 20 186 := Or.inr ⟨base20_186,init20_186⟩
def base20_187 : Nat := baseWord 20 187
theorem init20_187 : initialOK (boxAt 20 187) (cachedGrid 20 187) base20_187 = true ∧
    basicTree 20 187 base20_187 = true := by
  have h : (initialOK (boxAt 20 187) (cachedGrid 20 187) base20_187 &&
      basicTree 20 187 base20_187) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_187 : Prepared 20 187 := Or.inr ⟨base20_187,init20_187⟩
def base20_188 : Nat := baseWord 20 188
theorem init20_188 : initialOK (boxAt 20 188) (cachedGrid 20 188) base20_188 = true ∧
    basicTree 20 188 base20_188 = true := by
  have h : (initialOK (boxAt 20 188) (cachedGrid 20 188) base20_188 &&
      basicTree 20 188 base20_188) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_188 : Prepared 20 188 := Or.inr ⟨base20_188,init20_188⟩
def base20_189 : Nat := baseWord 20 189
theorem init20_189 : initialOK (boxAt 20 189) (cachedGrid 20 189) base20_189 = true ∧
    basicTree 20 189 base20_189 = true := by
  have h : (initialOK (boxAt 20 189) (cachedGrid 20 189) base20_189 &&
      basicTree 20 189 base20_189) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_189 : Prepared 20 189 := Or.inr ⟨base20_189,init20_189⟩
def base20_190 : Nat := baseWord 20 190
theorem init20_190 : initialOK (boxAt 20 190) (cachedGrid 20 190) base20_190 = true ∧
    basicTree 20 190 base20_190 = true := by
  have h : (initialOK (boxAt 20 190) (cachedGrid 20 190) base20_190 &&
      basicTree 20 190 base20_190) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_190 : Prepared 20 190 := Or.inr ⟨base20_190,init20_190⟩
def base20_191 : Nat := baseWord 20 191
theorem init20_191 : initialOK (boxAt 20 191) (cachedGrid 20 191) base20_191 = true ∧
    basicTree 20 191 base20_191 = true := by
  have h : (initialOK (boxAt 20 191) (cachedGrid 20 191) base20_191 &&
      basicTree 20 191 base20_191) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_191 : Prepared 20 191 := Or.inr ⟨base20_191,init20_191⟩

end Stage8Universal.D512
