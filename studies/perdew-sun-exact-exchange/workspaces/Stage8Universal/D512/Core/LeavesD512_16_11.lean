import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base16_176 : Nat := baseWord 16 176
theorem init16_176 : initialOK (boxAt 16 176) (cachedGrid 16 176) base16_176 = true ∧
    basicTree 16 176 base16_176 = true := by
  have h : (initialOK (boxAt 16 176) (cachedGrid 16 176) base16_176 &&
      basicTree 16 176 base16_176) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_176 : Prepared 16 176 := Or.inr ⟨base16_176,init16_176⟩
def base16_177 : Nat := baseWord 16 177
theorem init16_177 : initialOK (boxAt 16 177) (cachedGrid 16 177) base16_177 = true ∧
    basicTree 16 177 base16_177 = true := by
  have h : (initialOK (boxAt 16 177) (cachedGrid 16 177) base16_177 &&
      basicTree 16 177 base16_177) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_177 : Prepared 16 177 := Or.inr ⟨base16_177,init16_177⟩
def base16_178 : Nat := baseWord 16 178
theorem init16_178 : initialOK (boxAt 16 178) (cachedGrid 16 178) base16_178 = true ∧
    basicTree 16 178 base16_178 = true := by
  have h : (initialOK (boxAt 16 178) (cachedGrid 16 178) base16_178 &&
      basicTree 16 178 base16_178) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_178 : Prepared 16 178 := Or.inr ⟨base16_178,init16_178⟩
def base16_179 : Nat := baseWord 16 179
theorem init16_179 : initialOK (boxAt 16 179) (cachedGrid 16 179) base16_179 = true ∧
    basicTree 16 179 base16_179 = true := by
  have h : (initialOK (boxAt 16 179) (cachedGrid 16 179) base16_179 &&
      basicTree 16 179 base16_179) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_179 : Prepared 16 179 := Or.inr ⟨base16_179,init16_179⟩
def base16_180 : Nat := baseWord 16 180
theorem init16_180 : initialOK (boxAt 16 180) (cachedGrid 16 180) base16_180 = true ∧
    basicTree 16 180 base16_180 = true := by
  have h : (initialOK (boxAt 16 180) (cachedGrid 16 180) base16_180 &&
      basicTree 16 180 base16_180) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_180 : Prepared 16 180 := Or.inr ⟨base16_180,init16_180⟩
def base16_181 : Nat := baseWord 16 181
theorem init16_181 : initialOK (boxAt 16 181) (cachedGrid 16 181) base16_181 = true ∧
    basicTree 16 181 base16_181 = true := by
  have h : (initialOK (boxAt 16 181) (cachedGrid 16 181) base16_181 &&
      basicTree 16 181 base16_181) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_181 : Prepared 16 181 := Or.inr ⟨base16_181,init16_181⟩
def base16_182 : Nat := baseWord 16 182
theorem init16_182 : initialOK (boxAt 16 182) (cachedGrid 16 182) base16_182 = true ∧
    basicTree 16 182 base16_182 = true := by
  have h : (initialOK (boxAt 16 182) (cachedGrid 16 182) base16_182 &&
      basicTree 16 182 base16_182) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_182 : Prepared 16 182 := Or.inr ⟨base16_182,init16_182⟩
def base16_183 : Nat := baseWord 16 183
theorem init16_183 : initialOK (boxAt 16 183) (cachedGrid 16 183) base16_183 = true ∧
    basicTree 16 183 base16_183 = true := by
  have h : (initialOK (boxAt 16 183) (cachedGrid 16 183) base16_183 &&
      basicTree 16 183 base16_183) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_183 : Prepared 16 183 := Or.inr ⟨base16_183,init16_183⟩
def base16_184 : Nat := baseWord 16 184
theorem init16_184 : initialOK (boxAt 16 184) (cachedGrid 16 184) base16_184 = true ∧
    basicTree 16 184 base16_184 = true := by
  have h : (initialOK (boxAt 16 184) (cachedGrid 16 184) base16_184 &&
      basicTree 16 184 base16_184) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_184 : Prepared 16 184 := Or.inr ⟨base16_184,init16_184⟩
def base16_185 : Nat := baseWord 16 185
theorem init16_185 : initialOK (boxAt 16 185) (cachedGrid 16 185) base16_185 = true ∧
    basicTree 16 185 base16_185 = true := by
  have h : (initialOK (boxAt 16 185) (cachedGrid 16 185) base16_185 &&
      basicTree 16 185 base16_185) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_185 : Prepared 16 185 := Or.inr ⟨base16_185,init16_185⟩
def base16_186 : Nat := baseWord 16 186
theorem init16_186 : initialOK (boxAt 16 186) (cachedGrid 16 186) base16_186 = true ∧
    basicTree 16 186 base16_186 = true := by
  have h : (initialOK (boxAt 16 186) (cachedGrid 16 186) base16_186 &&
      basicTree 16 186 base16_186) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_186 : Prepared 16 186 := Or.inr ⟨base16_186,init16_186⟩
def base16_187 : Nat := baseWord 16 187
theorem init16_187 : initialOK (boxAt 16 187) (cachedGrid 16 187) base16_187 = true ∧
    basicTree 16 187 base16_187 = true := by
  have h : (initialOK (boxAt 16 187) (cachedGrid 16 187) base16_187 &&
      basicTree 16 187 base16_187) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_187 : Prepared 16 187 := Or.inr ⟨base16_187,init16_187⟩
def base16_188 : Nat := baseWord 16 188
theorem init16_188 : initialOK (boxAt 16 188) (cachedGrid 16 188) base16_188 = true ∧
    basicTree 16 188 base16_188 = true := by
  have h : (initialOK (boxAt 16 188) (cachedGrid 16 188) base16_188 &&
      basicTree 16 188 base16_188) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_188 : Prepared 16 188 := Or.inr ⟨base16_188,init16_188⟩
def base16_189 : Nat := baseWord 16 189
theorem init16_189 : initialOK (boxAt 16 189) (cachedGrid 16 189) base16_189 = true ∧
    basicTree 16 189 base16_189 = true := by
  have h : (initialOK (boxAt 16 189) (cachedGrid 16 189) base16_189 &&
      basicTree 16 189 base16_189) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_189 : Prepared 16 189 := Or.inr ⟨base16_189,init16_189⟩
def base16_190 : Nat := baseWord 16 190
theorem init16_190 : initialOK (boxAt 16 190) (cachedGrid 16 190) base16_190 = true ∧
    basicTree 16 190 base16_190 = true := by
  have h : (initialOK (boxAt 16 190) (cachedGrid 16 190) base16_190 &&
      basicTree 16 190 base16_190) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_190 : Prepared 16 190 := Or.inr ⟨base16_190,init16_190⟩
def base16_191 : Nat := baseWord 16 191
theorem init16_191 : initialOK (boxAt 16 191) (cachedGrid 16 191) base16_191 = true ∧
    basicTree 16 191 base16_191 = true := by
  have h : (initialOK (boxAt 16 191) (cachedGrid 16 191) base16_191 &&
      basicTree 16 191 base16_191) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_191 : Prepared 16 191 := Or.inr ⟨base16_191,init16_191⟩

end Stage8Universal.D512
