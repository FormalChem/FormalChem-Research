import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base21_176 : Nat := baseWord 21 176
theorem init21_176 : initialOK (boxAt 21 176) (cachedGrid 21 176) base21_176 = true ∧
    basicTree 21 176 base21_176 = true := by
  have h : (initialOK (boxAt 21 176) (cachedGrid 21 176) base21_176 &&
      basicTree 21 176 base21_176) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_176 : Prepared 21 176 := Or.inr ⟨base21_176,init21_176⟩
def base21_177 : Nat := baseWord 21 177
theorem init21_177 : initialOK (boxAt 21 177) (cachedGrid 21 177) base21_177 = true ∧
    basicTree 21 177 base21_177 = true := by
  have h : (initialOK (boxAt 21 177) (cachedGrid 21 177) base21_177 &&
      basicTree 21 177 base21_177) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_177 : Prepared 21 177 := Or.inr ⟨base21_177,init21_177⟩
def base21_178 : Nat := baseWord 21 178
theorem init21_178 : initialOK (boxAt 21 178) (cachedGrid 21 178) base21_178 = true ∧
    basicTree 21 178 base21_178 = true := by
  have h : (initialOK (boxAt 21 178) (cachedGrid 21 178) base21_178 &&
      basicTree 21 178 base21_178) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_178 : Prepared 21 178 := Or.inr ⟨base21_178,init21_178⟩
def base21_179 : Nat := baseWord 21 179
theorem init21_179 : initialOK (boxAt 21 179) (cachedGrid 21 179) base21_179 = true ∧
    basicTree 21 179 base21_179 = true := by
  have h : (initialOK (boxAt 21 179) (cachedGrid 21 179) base21_179 &&
      basicTree 21 179 base21_179) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_179 : Prepared 21 179 := Or.inr ⟨base21_179,init21_179⟩
def base21_180 : Nat := baseWord 21 180
theorem init21_180 : initialOK (boxAt 21 180) (cachedGrid 21 180) base21_180 = true ∧
    basicTree 21 180 base21_180 = true := by
  have h : (initialOK (boxAt 21 180) (cachedGrid 21 180) base21_180 &&
      basicTree 21 180 base21_180) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_180 : Prepared 21 180 := Or.inr ⟨base21_180,init21_180⟩
def base21_181 : Nat := baseWord 21 181
theorem init21_181 : initialOK (boxAt 21 181) (cachedGrid 21 181) base21_181 = true ∧
    basicTree 21 181 base21_181 = true := by
  have h : (initialOK (boxAt 21 181) (cachedGrid 21 181) base21_181 &&
      basicTree 21 181 base21_181) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_181 : Prepared 21 181 := Or.inr ⟨base21_181,init21_181⟩
def base21_182 : Nat := baseWord 21 182
theorem init21_182 : initialOK (boxAt 21 182) (cachedGrid 21 182) base21_182 = true ∧
    basicTree 21 182 base21_182 = true := by
  have h : (initialOK (boxAt 21 182) (cachedGrid 21 182) base21_182 &&
      basicTree 21 182 base21_182) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_182 : Prepared 21 182 := Or.inr ⟨base21_182,init21_182⟩
def base21_183 : Nat := baseWord 21 183
theorem init21_183 : initialOK (boxAt 21 183) (cachedGrid 21 183) base21_183 = true ∧
    basicTree 21 183 base21_183 = true := by
  have h : (initialOK (boxAt 21 183) (cachedGrid 21 183) base21_183 &&
      basicTree 21 183 base21_183) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_183 : Prepared 21 183 := Or.inr ⟨base21_183,init21_183⟩
def base21_184 : Nat := baseWord 21 184
theorem init21_184 : initialOK (boxAt 21 184) (cachedGrid 21 184) base21_184 = true ∧
    basicTree 21 184 base21_184 = true := by
  have h : (initialOK (boxAt 21 184) (cachedGrid 21 184) base21_184 &&
      basicTree 21 184 base21_184) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_184 : Prepared 21 184 := Or.inr ⟨base21_184,init21_184⟩
def base21_185 : Nat := baseWord 21 185
theorem init21_185 : initialOK (boxAt 21 185) (cachedGrid 21 185) base21_185 = true ∧
    basicTree 21 185 base21_185 = true := by
  have h : (initialOK (boxAt 21 185) (cachedGrid 21 185) base21_185 &&
      basicTree 21 185 base21_185) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_185 : Prepared 21 185 := Or.inr ⟨base21_185,init21_185⟩
def base21_186 : Nat := baseWord 21 186
theorem init21_186 : initialOK (boxAt 21 186) (cachedGrid 21 186) base21_186 = true ∧
    basicTree 21 186 base21_186 = true := by
  have h : (initialOK (boxAt 21 186) (cachedGrid 21 186) base21_186 &&
      basicTree 21 186 base21_186) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_186 : Prepared 21 186 := Or.inr ⟨base21_186,init21_186⟩
def base21_187 : Nat := baseWord 21 187
theorem init21_187 : initialOK (boxAt 21 187) (cachedGrid 21 187) base21_187 = true ∧
    basicTree 21 187 base21_187 = true := by
  have h : (initialOK (boxAt 21 187) (cachedGrid 21 187) base21_187 &&
      basicTree 21 187 base21_187) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_187 : Prepared 21 187 := Or.inr ⟨base21_187,init21_187⟩
def base21_188 : Nat := baseWord 21 188
theorem init21_188 : initialOK (boxAt 21 188) (cachedGrid 21 188) base21_188 = true ∧
    basicTree 21 188 base21_188 = true := by
  have h : (initialOK (boxAt 21 188) (cachedGrid 21 188) base21_188 &&
      basicTree 21 188 base21_188) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_188 : Prepared 21 188 := Or.inr ⟨base21_188,init21_188⟩
def base21_189 : Nat := baseWord 21 189
theorem init21_189 : initialOK (boxAt 21 189) (cachedGrid 21 189) base21_189 = true ∧
    basicTree 21 189 base21_189 = true := by
  have h : (initialOK (boxAt 21 189) (cachedGrid 21 189) base21_189 &&
      basicTree 21 189 base21_189) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_189 : Prepared 21 189 := Or.inr ⟨base21_189,init21_189⟩
def base21_190 : Nat := baseWord 21 190
theorem init21_190 : initialOK (boxAt 21 190) (cachedGrid 21 190) base21_190 = true ∧
    basicTree 21 190 base21_190 = true := by
  have h : (initialOK (boxAt 21 190) (cachedGrid 21 190) base21_190 &&
      basicTree 21 190 base21_190) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_190 : Prepared 21 190 := Or.inr ⟨base21_190,init21_190⟩
def base21_191 : Nat := baseWord 21 191
theorem init21_191 : initialOK (boxAt 21 191) (cachedGrid 21 191) base21_191 = true ∧
    basicTree 21 191 base21_191 = true := by
  have h : (initialOK (boxAt 21 191) (cachedGrid 21 191) base21_191 &&
      basicTree 21 191 base21_191) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_191 : Prepared 21 191 := Or.inr ⟨base21_191,init21_191⟩

end Stage8Universal.D512
