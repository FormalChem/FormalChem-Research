import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base38_176 : Nat := baseWord 38 176
theorem init38_176 : initialOK (boxAt 38 176) (cachedGrid 38 176) base38_176 = true ∧
    basicTree 38 176 base38_176 = true := by
  have h : (initialOK (boxAt 38 176) (cachedGrid 38 176) base38_176 &&
      basicTree 38 176 base38_176) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_176 : Prepared 38 176 := Or.inr ⟨base38_176,init38_176⟩
def base38_177 : Nat := baseWord 38 177
theorem init38_177 : initialOK (boxAt 38 177) (cachedGrid 38 177) base38_177 = true ∧
    basicTree 38 177 base38_177 = true := by
  have h : (initialOK (boxAt 38 177) (cachedGrid 38 177) base38_177 &&
      basicTree 38 177 base38_177) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_177 : Prepared 38 177 := Or.inr ⟨base38_177,init38_177⟩
def base38_178 : Nat := baseWord 38 178
theorem init38_178 : initialOK (boxAt 38 178) (cachedGrid 38 178) base38_178 = true ∧
    basicTree 38 178 base38_178 = true := by
  have h : (initialOK (boxAt 38 178) (cachedGrid 38 178) base38_178 &&
      basicTree 38 178 base38_178) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_178 : Prepared 38 178 := Or.inr ⟨base38_178,init38_178⟩
def base38_179 : Nat := baseWord 38 179
theorem init38_179 : initialOK (boxAt 38 179) (cachedGrid 38 179) base38_179 = true ∧
    basicTree 38 179 base38_179 = true := by
  have h : (initialOK (boxAt 38 179) (cachedGrid 38 179) base38_179 &&
      basicTree 38 179 base38_179) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_179 : Prepared 38 179 := Or.inr ⟨base38_179,init38_179⟩
def base38_180 : Nat := baseWord 38 180
theorem init38_180 : initialOK (boxAt 38 180) (cachedGrid 38 180) base38_180 = true ∧
    basicTree 38 180 base38_180 = true := by
  have h : (initialOK (boxAt 38 180) (cachedGrid 38 180) base38_180 &&
      basicTree 38 180 base38_180) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_180 : Prepared 38 180 := Or.inr ⟨base38_180,init38_180⟩
def base38_181 : Nat := baseWord 38 181
theorem init38_181 : initialOK (boxAt 38 181) (cachedGrid 38 181) base38_181 = true ∧
    basicTree 38 181 base38_181 = true := by
  have h : (initialOK (boxAt 38 181) (cachedGrid 38 181) base38_181 &&
      basicTree 38 181 base38_181) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_181 : Prepared 38 181 := Or.inr ⟨base38_181,init38_181⟩
def base38_182 : Nat := baseWord 38 182
theorem init38_182 : initialOK (boxAt 38 182) (cachedGrid 38 182) base38_182 = true ∧
    basicTree 38 182 base38_182 = true := by
  have h : (initialOK (boxAt 38 182) (cachedGrid 38 182) base38_182 &&
      basicTree 38 182 base38_182) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_182 : Prepared 38 182 := Or.inr ⟨base38_182,init38_182⟩
def base38_183 : Nat := baseWord 38 183
theorem init38_183 : initialOK (boxAt 38 183) (cachedGrid 38 183) base38_183 = true ∧
    basicTree 38 183 base38_183 = true := by
  have h : (initialOK (boxAt 38 183) (cachedGrid 38 183) base38_183 &&
      basicTree 38 183 base38_183) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_183 : Prepared 38 183 := Or.inr ⟨base38_183,init38_183⟩
def base38_184 : Nat := baseWord 38 184
theorem init38_184 : initialOK (boxAt 38 184) (cachedGrid 38 184) base38_184 = true ∧
    basicTree 38 184 base38_184 = true := by
  have h : (initialOK (boxAt 38 184) (cachedGrid 38 184) base38_184 &&
      basicTree 38 184 base38_184) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_184 : Prepared 38 184 := Or.inr ⟨base38_184,init38_184⟩
def base38_185 : Nat := baseWord 38 185
theorem init38_185 : initialOK (boxAt 38 185) (cachedGrid 38 185) base38_185 = true ∧
    basicTree 38 185 base38_185 = true := by
  have h : (initialOK (boxAt 38 185) (cachedGrid 38 185) base38_185 &&
      basicTree 38 185 base38_185) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_185 : Prepared 38 185 := Or.inr ⟨base38_185,init38_185⟩
def base38_186 : Nat := baseWord 38 186
theorem init38_186 : initialOK (boxAt 38 186) (cachedGrid 38 186) base38_186 = true ∧
    basicTree 38 186 base38_186 = true := by
  have h : (initialOK (boxAt 38 186) (cachedGrid 38 186) base38_186 &&
      basicTree 38 186 base38_186) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_186 : Prepared 38 186 := Or.inr ⟨base38_186,init38_186⟩
def base38_187 : Nat := baseWord 38 187
theorem init38_187 : initialOK (boxAt 38 187) (cachedGrid 38 187) base38_187 = true ∧
    basicTree 38 187 base38_187 = true := by
  have h : (initialOK (boxAt 38 187) (cachedGrid 38 187) base38_187 &&
      basicTree 38 187 base38_187) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_187 : Prepared 38 187 := Or.inr ⟨base38_187,init38_187⟩
def base38_188 : Nat := baseWord 38 188
theorem init38_188 : initialOK (boxAt 38 188) (cachedGrid 38 188) base38_188 = true ∧
    basicTree 38 188 base38_188 = true := by
  have h : (initialOK (boxAt 38 188) (cachedGrid 38 188) base38_188 &&
      basicTree 38 188 base38_188) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_188 : Prepared 38 188 := Or.inr ⟨base38_188,init38_188⟩
def base38_189 : Nat := baseWord 38 189
theorem init38_189 : initialOK (boxAt 38 189) (cachedGrid 38 189) base38_189 = true ∧
    basicTree 38 189 base38_189 = true := by
  have h : (initialOK (boxAt 38 189) (cachedGrid 38 189) base38_189 &&
      basicTree 38 189 base38_189) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_189 : Prepared 38 189 := Or.inr ⟨base38_189,init38_189⟩
def base38_190 : Nat := baseWord 38 190
theorem init38_190 : initialOK (boxAt 38 190) (cachedGrid 38 190) base38_190 = true ∧
    basicTree 38 190 base38_190 = true := by
  have h : (initialOK (boxAt 38 190) (cachedGrid 38 190) base38_190 &&
      basicTree 38 190 base38_190) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_190 : Prepared 38 190 := Or.inr ⟨base38_190,init38_190⟩
def base38_191 : Nat := baseWord 38 191
theorem init38_191 : initialOK (boxAt 38 191) (cachedGrid 38 191) base38_191 = true ∧
    basicTree 38 191 base38_191 = true := by
  have h : (initialOK (boxAt 38 191) (cachedGrid 38 191) base38_191 &&
      basicTree 38 191 base38_191) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_191 : Prepared 38 191 := Or.inr ⟨base38_191,init38_191⟩

end Stage8Universal.D512
