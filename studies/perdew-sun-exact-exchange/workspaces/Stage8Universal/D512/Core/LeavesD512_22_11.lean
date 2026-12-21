import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base22_176 : Nat := baseWord 22 176
theorem init22_176 : initialOK (boxAt 22 176) (cachedGrid 22 176) base22_176 = true ∧
    basicTree 22 176 base22_176 = true := by
  have h : (initialOK (boxAt 22 176) (cachedGrid 22 176) base22_176 &&
      basicTree 22 176 base22_176) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_176 : Prepared 22 176 := Or.inr ⟨base22_176,init22_176⟩
def base22_177 : Nat := baseWord 22 177
theorem init22_177 : initialOK (boxAt 22 177) (cachedGrid 22 177) base22_177 = true ∧
    basicTree 22 177 base22_177 = true := by
  have h : (initialOK (boxAt 22 177) (cachedGrid 22 177) base22_177 &&
      basicTree 22 177 base22_177) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_177 : Prepared 22 177 := Or.inr ⟨base22_177,init22_177⟩
def base22_178 : Nat := baseWord 22 178
theorem init22_178 : initialOK (boxAt 22 178) (cachedGrid 22 178) base22_178 = true ∧
    basicTree 22 178 base22_178 = true := by
  have h : (initialOK (boxAt 22 178) (cachedGrid 22 178) base22_178 &&
      basicTree 22 178 base22_178) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_178 : Prepared 22 178 := Or.inr ⟨base22_178,init22_178⟩
def base22_179 : Nat := baseWord 22 179
theorem init22_179 : initialOK (boxAt 22 179) (cachedGrid 22 179) base22_179 = true ∧
    basicTree 22 179 base22_179 = true := by
  have h : (initialOK (boxAt 22 179) (cachedGrid 22 179) base22_179 &&
      basicTree 22 179 base22_179) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_179 : Prepared 22 179 := Or.inr ⟨base22_179,init22_179⟩
def base22_180 : Nat := baseWord 22 180
theorem init22_180 : initialOK (boxAt 22 180) (cachedGrid 22 180) base22_180 = true ∧
    basicTree 22 180 base22_180 = true := by
  have h : (initialOK (boxAt 22 180) (cachedGrid 22 180) base22_180 &&
      basicTree 22 180 base22_180) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_180 : Prepared 22 180 := Or.inr ⟨base22_180,init22_180⟩
def base22_181 : Nat := baseWord 22 181
theorem init22_181 : initialOK (boxAt 22 181) (cachedGrid 22 181) base22_181 = true ∧
    basicTree 22 181 base22_181 = true := by
  have h : (initialOK (boxAt 22 181) (cachedGrid 22 181) base22_181 &&
      basicTree 22 181 base22_181) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_181 : Prepared 22 181 := Or.inr ⟨base22_181,init22_181⟩
def base22_182 : Nat := baseWord 22 182
theorem init22_182 : initialOK (boxAt 22 182) (cachedGrid 22 182) base22_182 = true ∧
    basicTree 22 182 base22_182 = true := by
  have h : (initialOK (boxAt 22 182) (cachedGrid 22 182) base22_182 &&
      basicTree 22 182 base22_182) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_182 : Prepared 22 182 := Or.inr ⟨base22_182,init22_182⟩
def base22_183 : Nat := baseWord 22 183
theorem init22_183 : initialOK (boxAt 22 183) (cachedGrid 22 183) base22_183 = true ∧
    basicTree 22 183 base22_183 = true := by
  have h : (initialOK (boxAt 22 183) (cachedGrid 22 183) base22_183 &&
      basicTree 22 183 base22_183) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_183 : Prepared 22 183 := Or.inr ⟨base22_183,init22_183⟩
def base22_184 : Nat := baseWord 22 184
theorem init22_184 : initialOK (boxAt 22 184) (cachedGrid 22 184) base22_184 = true ∧
    basicTree 22 184 base22_184 = true := by
  have h : (initialOK (boxAt 22 184) (cachedGrid 22 184) base22_184 &&
      basicTree 22 184 base22_184) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_184 : Prepared 22 184 := Or.inr ⟨base22_184,init22_184⟩
def base22_185 : Nat := baseWord 22 185
theorem init22_185 : initialOK (boxAt 22 185) (cachedGrid 22 185) base22_185 = true ∧
    basicTree 22 185 base22_185 = true := by
  have h : (initialOK (boxAt 22 185) (cachedGrid 22 185) base22_185 &&
      basicTree 22 185 base22_185) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_185 : Prepared 22 185 := Or.inr ⟨base22_185,init22_185⟩
def base22_186 : Nat := baseWord 22 186
theorem init22_186 : initialOK (boxAt 22 186) (cachedGrid 22 186) base22_186 = true ∧
    basicTree 22 186 base22_186 = true := by
  have h : (initialOK (boxAt 22 186) (cachedGrid 22 186) base22_186 &&
      basicTree 22 186 base22_186) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_186 : Prepared 22 186 := Or.inr ⟨base22_186,init22_186⟩
def base22_187 : Nat := baseWord 22 187
theorem init22_187 : initialOK (boxAt 22 187) (cachedGrid 22 187) base22_187 = true ∧
    basicTree 22 187 base22_187 = true := by
  have h : (initialOK (boxAt 22 187) (cachedGrid 22 187) base22_187 &&
      basicTree 22 187 base22_187) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_187 : Prepared 22 187 := Or.inr ⟨base22_187,init22_187⟩
def base22_188 : Nat := baseWord 22 188
theorem init22_188 : initialOK (boxAt 22 188) (cachedGrid 22 188) base22_188 = true ∧
    basicTree 22 188 base22_188 = true := by
  have h : (initialOK (boxAt 22 188) (cachedGrid 22 188) base22_188 &&
      basicTree 22 188 base22_188) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_188 : Prepared 22 188 := Or.inr ⟨base22_188,init22_188⟩
def base22_189 : Nat := baseWord 22 189
theorem init22_189 : initialOK (boxAt 22 189) (cachedGrid 22 189) base22_189 = true ∧
    basicTree 22 189 base22_189 = true := by
  have h : (initialOK (boxAt 22 189) (cachedGrid 22 189) base22_189 &&
      basicTree 22 189 base22_189) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_189 : Prepared 22 189 := Or.inr ⟨base22_189,init22_189⟩
def base22_190 : Nat := baseWord 22 190
theorem init22_190 : initialOK (boxAt 22 190) (cachedGrid 22 190) base22_190 = true ∧
    basicTree 22 190 base22_190 = true := by
  have h : (initialOK (boxAt 22 190) (cachedGrid 22 190) base22_190 &&
      basicTree 22 190 base22_190) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_190 : Prepared 22 190 := Or.inr ⟨base22_190,init22_190⟩
def base22_191 : Nat := baseWord 22 191
theorem init22_191 : initialOK (boxAt 22 191) (cachedGrid 22 191) base22_191 = true ∧
    basicTree 22 191 base22_191 = true := by
  have h : (initialOK (boxAt 22 191) (cachedGrid 22 191) base22_191 &&
      basicTree 22 191 base22_191) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_191 : Prepared 22 191 := Or.inr ⟨base22_191,init22_191⟩

end Stage8Universal.D512
