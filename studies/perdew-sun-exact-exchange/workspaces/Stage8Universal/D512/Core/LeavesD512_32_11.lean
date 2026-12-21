import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base32_176 : Nat := baseWord 32 176
theorem init32_176 : initialOK (boxAt 32 176) (cachedGrid 32 176) base32_176 = true ∧
    basicTree 32 176 base32_176 = true := by
  have h : (initialOK (boxAt 32 176) (cachedGrid 32 176) base32_176 &&
      basicTree 32 176 base32_176) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_176 : Prepared 32 176 := Or.inr ⟨base32_176,init32_176⟩
def base32_177 : Nat := baseWord 32 177
theorem init32_177 : initialOK (boxAt 32 177) (cachedGrid 32 177) base32_177 = true ∧
    basicTree 32 177 base32_177 = true := by
  have h : (initialOK (boxAt 32 177) (cachedGrid 32 177) base32_177 &&
      basicTree 32 177 base32_177) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_177 : Prepared 32 177 := Or.inr ⟨base32_177,init32_177⟩
def base32_178 : Nat := baseWord 32 178
theorem init32_178 : initialOK (boxAt 32 178) (cachedGrid 32 178) base32_178 = true ∧
    basicTree 32 178 base32_178 = true := by
  have h : (initialOK (boxAt 32 178) (cachedGrid 32 178) base32_178 &&
      basicTree 32 178 base32_178) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_178 : Prepared 32 178 := Or.inr ⟨base32_178,init32_178⟩
def base32_179 : Nat := baseWord 32 179
theorem init32_179 : initialOK (boxAt 32 179) (cachedGrid 32 179) base32_179 = true ∧
    basicTree 32 179 base32_179 = true := by
  have h : (initialOK (boxAt 32 179) (cachedGrid 32 179) base32_179 &&
      basicTree 32 179 base32_179) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_179 : Prepared 32 179 := Or.inr ⟨base32_179,init32_179⟩
def base32_180 : Nat := baseWord 32 180
theorem init32_180 : initialOK (boxAt 32 180) (cachedGrid 32 180) base32_180 = true ∧
    basicTree 32 180 base32_180 = true := by
  have h : (initialOK (boxAt 32 180) (cachedGrid 32 180) base32_180 &&
      basicTree 32 180 base32_180) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_180 : Prepared 32 180 := Or.inr ⟨base32_180,init32_180⟩
def base32_181 : Nat := baseWord 32 181
theorem init32_181 : initialOK (boxAt 32 181) (cachedGrid 32 181) base32_181 = true ∧
    basicTree 32 181 base32_181 = true := by
  have h : (initialOK (boxAt 32 181) (cachedGrid 32 181) base32_181 &&
      basicTree 32 181 base32_181) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_181 : Prepared 32 181 := Or.inr ⟨base32_181,init32_181⟩
def base32_182 : Nat := baseWord 32 182
theorem init32_182 : initialOK (boxAt 32 182) (cachedGrid 32 182) base32_182 = true ∧
    basicTree 32 182 base32_182 = true := by
  have h : (initialOK (boxAt 32 182) (cachedGrid 32 182) base32_182 &&
      basicTree 32 182 base32_182) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_182 : Prepared 32 182 := Or.inr ⟨base32_182,init32_182⟩
def base32_183 : Nat := baseWord 32 183
theorem init32_183 : initialOK (boxAt 32 183) (cachedGrid 32 183) base32_183 = true ∧
    basicTree 32 183 base32_183 = true := by
  have h : (initialOK (boxAt 32 183) (cachedGrid 32 183) base32_183 &&
      basicTree 32 183 base32_183) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_183 : Prepared 32 183 := Or.inr ⟨base32_183,init32_183⟩
def base32_184 : Nat := baseWord 32 184
theorem init32_184 : initialOK (boxAt 32 184) (cachedGrid 32 184) base32_184 = true ∧
    basicTree 32 184 base32_184 = true := by
  have h : (initialOK (boxAt 32 184) (cachedGrid 32 184) base32_184 &&
      basicTree 32 184 base32_184) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_184 : Prepared 32 184 := Or.inr ⟨base32_184,init32_184⟩
def base32_185 : Nat := baseWord 32 185
theorem init32_185 : initialOK (boxAt 32 185) (cachedGrid 32 185) base32_185 = true ∧
    basicTree 32 185 base32_185 = true := by
  have h : (initialOK (boxAt 32 185) (cachedGrid 32 185) base32_185 &&
      basicTree 32 185 base32_185) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_185 : Prepared 32 185 := Or.inr ⟨base32_185,init32_185⟩
def base32_186 : Nat := baseWord 32 186
theorem init32_186 : initialOK (boxAt 32 186) (cachedGrid 32 186) base32_186 = true ∧
    basicTree 32 186 base32_186 = true := by
  have h : (initialOK (boxAt 32 186) (cachedGrid 32 186) base32_186 &&
      basicTree 32 186 base32_186) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_186 : Prepared 32 186 := Or.inr ⟨base32_186,init32_186⟩
def base32_187 : Nat := baseWord 32 187
theorem init32_187 : initialOK (boxAt 32 187) (cachedGrid 32 187) base32_187 = true ∧
    basicTree 32 187 base32_187 = true := by
  have h : (initialOK (boxAt 32 187) (cachedGrid 32 187) base32_187 &&
      basicTree 32 187 base32_187) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_187 : Prepared 32 187 := Or.inr ⟨base32_187,init32_187⟩
def base32_188 : Nat := baseWord 32 188
theorem init32_188 : initialOK (boxAt 32 188) (cachedGrid 32 188) base32_188 = true ∧
    basicTree 32 188 base32_188 = true := by
  have h : (initialOK (boxAt 32 188) (cachedGrid 32 188) base32_188 &&
      basicTree 32 188 base32_188) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_188 : Prepared 32 188 := Or.inr ⟨base32_188,init32_188⟩
def base32_189 : Nat := baseWord 32 189
theorem init32_189 : initialOK (boxAt 32 189) (cachedGrid 32 189) base32_189 = true ∧
    basicTree 32 189 base32_189 = true := by
  have h : (initialOK (boxAt 32 189) (cachedGrid 32 189) base32_189 &&
      basicTree 32 189 base32_189) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_189 : Prepared 32 189 := Or.inr ⟨base32_189,init32_189⟩
def base32_190 : Nat := baseWord 32 190
theorem init32_190 : initialOK (boxAt 32 190) (cachedGrid 32 190) base32_190 = true ∧
    basicTree 32 190 base32_190 = true := by
  have h : (initialOK (boxAt 32 190) (cachedGrid 32 190) base32_190 &&
      basicTree 32 190 base32_190) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_190 : Prepared 32 190 := Or.inr ⟨base32_190,init32_190⟩
def base32_191 : Nat := baseWord 32 191
theorem init32_191 : initialOK (boxAt 32 191) (cachedGrid 32 191) base32_191 = true ∧
    basicTree 32 191 base32_191 = true := by
  have h : (initialOK (boxAt 32 191) (cachedGrid 32 191) base32_191 &&
      basicTree 32 191 base32_191) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_191 : Prepared 32 191 := Or.inr ⟨base32_191,init32_191⟩

end Stage8Universal.D512
