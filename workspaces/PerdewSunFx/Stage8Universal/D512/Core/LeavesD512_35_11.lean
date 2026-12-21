import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base35_176 : Nat := baseWord 35 176
theorem init35_176 : initialOK (boxAt 35 176) (cachedGrid 35 176) base35_176 = true ∧
    basicTree 35 176 base35_176 = true := by
  have h : (initialOK (boxAt 35 176) (cachedGrid 35 176) base35_176 &&
      basicTree 35 176 base35_176) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_176 : Prepared 35 176 := Or.inr ⟨base35_176,init35_176⟩
def base35_177 : Nat := baseWord 35 177
theorem init35_177 : initialOK (boxAt 35 177) (cachedGrid 35 177) base35_177 = true ∧
    basicTree 35 177 base35_177 = true := by
  have h : (initialOK (boxAt 35 177) (cachedGrid 35 177) base35_177 &&
      basicTree 35 177 base35_177) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_177 : Prepared 35 177 := Or.inr ⟨base35_177,init35_177⟩
def base35_178 : Nat := baseWord 35 178
theorem init35_178 : initialOK (boxAt 35 178) (cachedGrid 35 178) base35_178 = true ∧
    basicTree 35 178 base35_178 = true := by
  have h : (initialOK (boxAt 35 178) (cachedGrid 35 178) base35_178 &&
      basicTree 35 178 base35_178) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_178 : Prepared 35 178 := Or.inr ⟨base35_178,init35_178⟩
def base35_179 : Nat := baseWord 35 179
theorem init35_179 : initialOK (boxAt 35 179) (cachedGrid 35 179) base35_179 = true ∧
    basicTree 35 179 base35_179 = true := by
  have h : (initialOK (boxAt 35 179) (cachedGrid 35 179) base35_179 &&
      basicTree 35 179 base35_179) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_179 : Prepared 35 179 := Or.inr ⟨base35_179,init35_179⟩
def base35_180 : Nat := baseWord 35 180
theorem init35_180 : initialOK (boxAt 35 180) (cachedGrid 35 180) base35_180 = true ∧
    basicTree 35 180 base35_180 = true := by
  have h : (initialOK (boxAt 35 180) (cachedGrid 35 180) base35_180 &&
      basicTree 35 180 base35_180) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_180 : Prepared 35 180 := Or.inr ⟨base35_180,init35_180⟩
def base35_181 : Nat := baseWord 35 181
theorem init35_181 : initialOK (boxAt 35 181) (cachedGrid 35 181) base35_181 = true ∧
    basicTree 35 181 base35_181 = true := by
  have h : (initialOK (boxAt 35 181) (cachedGrid 35 181) base35_181 &&
      basicTree 35 181 base35_181) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_181 : Prepared 35 181 := Or.inr ⟨base35_181,init35_181⟩
def base35_182 : Nat := baseWord 35 182
theorem init35_182 : initialOK (boxAt 35 182) (cachedGrid 35 182) base35_182 = true ∧
    basicTree 35 182 base35_182 = true := by
  have h : (initialOK (boxAt 35 182) (cachedGrid 35 182) base35_182 &&
      basicTree 35 182 base35_182) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_182 : Prepared 35 182 := Or.inr ⟨base35_182,init35_182⟩
def base35_183 : Nat := baseWord 35 183
theorem init35_183 : initialOK (boxAt 35 183) (cachedGrid 35 183) base35_183 = true ∧
    basicTree 35 183 base35_183 = true := by
  have h : (initialOK (boxAt 35 183) (cachedGrid 35 183) base35_183 &&
      basicTree 35 183 base35_183) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_183 : Prepared 35 183 := Or.inr ⟨base35_183,init35_183⟩
def base35_184 : Nat := baseWord 35 184
theorem init35_184 : initialOK (boxAt 35 184) (cachedGrid 35 184) base35_184 = true ∧
    basicTree 35 184 base35_184 = true := by
  have h : (initialOK (boxAt 35 184) (cachedGrid 35 184) base35_184 &&
      basicTree 35 184 base35_184) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_184 : Prepared 35 184 := Or.inr ⟨base35_184,init35_184⟩
def base35_185 : Nat := baseWord 35 185
theorem init35_185 : initialOK (boxAt 35 185) (cachedGrid 35 185) base35_185 = true ∧
    basicTree 35 185 base35_185 = true := by
  have h : (initialOK (boxAt 35 185) (cachedGrid 35 185) base35_185 &&
      basicTree 35 185 base35_185) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_185 : Prepared 35 185 := Or.inr ⟨base35_185,init35_185⟩
def base35_186 : Nat := baseWord 35 186
theorem init35_186 : initialOK (boxAt 35 186) (cachedGrid 35 186) base35_186 = true ∧
    basicTree 35 186 base35_186 = true := by
  have h : (initialOK (boxAt 35 186) (cachedGrid 35 186) base35_186 &&
      basicTree 35 186 base35_186) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_186 : Prepared 35 186 := Or.inr ⟨base35_186,init35_186⟩
def base35_187 : Nat := baseWord 35 187
theorem init35_187 : initialOK (boxAt 35 187) (cachedGrid 35 187) base35_187 = true ∧
    basicTree 35 187 base35_187 = true := by
  have h : (initialOK (boxAt 35 187) (cachedGrid 35 187) base35_187 &&
      basicTree 35 187 base35_187) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_187 : Prepared 35 187 := Or.inr ⟨base35_187,init35_187⟩
def base35_188 : Nat := baseWord 35 188
theorem init35_188 : initialOK (boxAt 35 188) (cachedGrid 35 188) base35_188 = true ∧
    basicTree 35 188 base35_188 = true := by
  have h : (initialOK (boxAt 35 188) (cachedGrid 35 188) base35_188 &&
      basicTree 35 188 base35_188) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_188 : Prepared 35 188 := Or.inr ⟨base35_188,init35_188⟩
def base35_189 : Nat := baseWord 35 189
theorem init35_189 : initialOK (boxAt 35 189) (cachedGrid 35 189) base35_189 = true ∧
    basicTree 35 189 base35_189 = true := by
  have h : (initialOK (boxAt 35 189) (cachedGrid 35 189) base35_189 &&
      basicTree 35 189 base35_189) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_189 : Prepared 35 189 := Or.inr ⟨base35_189,init35_189⟩
def base35_190 : Nat := baseWord 35 190
theorem init35_190 : initialOK (boxAt 35 190) (cachedGrid 35 190) base35_190 = true ∧
    basicTree 35 190 base35_190 = true := by
  have h : (initialOK (boxAt 35 190) (cachedGrid 35 190) base35_190 &&
      basicTree 35 190 base35_190) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_190 : Prepared 35 190 := Or.inr ⟨base35_190,init35_190⟩
def base35_191 : Nat := baseWord 35 191
theorem init35_191 : initialOK (boxAt 35 191) (cachedGrid 35 191) base35_191 = true ∧
    basicTree 35 191 base35_191 = true := by
  have h : (initialOK (boxAt 35 191) (cachedGrid 35 191) base35_191 &&
      basicTree 35 191 base35_191) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_191 : Prepared 35 191 := Or.inr ⟨base35_191,init35_191⟩

end Stage8Universal.D512
