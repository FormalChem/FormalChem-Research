import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base2_176 : Nat := baseWord 2 176
theorem init2_176 : initialOK (boxAt 2 176) (cachedGrid 2 176) base2_176 = true ∧
    basicTree 2 176 base2_176 = true := by
  have h : (initialOK (boxAt 2 176) (cachedGrid 2 176) base2_176 &&
      basicTree 2 176 base2_176) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_176 : Prepared 2 176 := Or.inr ⟨base2_176,init2_176⟩
def base2_177 : Nat := baseWord 2 177
theorem init2_177 : initialOK (boxAt 2 177) (cachedGrid 2 177) base2_177 = true ∧
    basicTree 2 177 base2_177 = true := by
  have h : (initialOK (boxAt 2 177) (cachedGrid 2 177) base2_177 &&
      basicTree 2 177 base2_177) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_177 : Prepared 2 177 := Or.inr ⟨base2_177,init2_177⟩
def base2_178 : Nat := baseWord 2 178
theorem init2_178 : initialOK (boxAt 2 178) (cachedGrid 2 178) base2_178 = true ∧
    basicTree 2 178 base2_178 = true := by
  have h : (initialOK (boxAt 2 178) (cachedGrid 2 178) base2_178 &&
      basicTree 2 178 base2_178) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_178 : Prepared 2 178 := Or.inr ⟨base2_178,init2_178⟩
def base2_179 : Nat := baseWord 2 179
theorem init2_179 : initialOK (boxAt 2 179) (cachedGrid 2 179) base2_179 = true ∧
    basicTree 2 179 base2_179 = true := by
  have h : (initialOK (boxAt 2 179) (cachedGrid 2 179) base2_179 &&
      basicTree 2 179 base2_179) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_179 : Prepared 2 179 := Or.inr ⟨base2_179,init2_179⟩
def base2_180 : Nat := baseWord 2 180
theorem init2_180 : initialOK (boxAt 2 180) (cachedGrid 2 180) base2_180 = true ∧
    basicTree 2 180 base2_180 = true := by
  have h : (initialOK (boxAt 2 180) (cachedGrid 2 180) base2_180 &&
      basicTree 2 180 base2_180) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_180 : Prepared 2 180 := Or.inr ⟨base2_180,init2_180⟩
def base2_181 : Nat := baseWord 2 181
theorem init2_181 : initialOK (boxAt 2 181) (cachedGrid 2 181) base2_181 = true ∧
    basicTree 2 181 base2_181 = true := by
  have h : (initialOK (boxAt 2 181) (cachedGrid 2 181) base2_181 &&
      basicTree 2 181 base2_181) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_181 : Prepared 2 181 := Or.inr ⟨base2_181,init2_181⟩
def base2_182 : Nat := baseWord 2 182
theorem init2_182 : initialOK (boxAt 2 182) (cachedGrid 2 182) base2_182 = true ∧
    basicTree 2 182 base2_182 = true := by
  have h : (initialOK (boxAt 2 182) (cachedGrid 2 182) base2_182 &&
      basicTree 2 182 base2_182) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_182 : Prepared 2 182 := Or.inr ⟨base2_182,init2_182⟩
def base2_183 : Nat := baseWord 2 183
theorem init2_183 : initialOK (boxAt 2 183) (cachedGrid 2 183) base2_183 = true ∧
    basicTree 2 183 base2_183 = true := by
  have h : (initialOK (boxAt 2 183) (cachedGrid 2 183) base2_183 &&
      basicTree 2 183 base2_183) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_183 : Prepared 2 183 := Or.inr ⟨base2_183,init2_183⟩
def base2_184 : Nat := baseWord 2 184
theorem init2_184 : initialOK (boxAt 2 184) (cachedGrid 2 184) base2_184 = true ∧
    basicTree 2 184 base2_184 = true := by
  have h : (initialOK (boxAt 2 184) (cachedGrid 2 184) base2_184 &&
      basicTree 2 184 base2_184) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_184 : Prepared 2 184 := Or.inr ⟨base2_184,init2_184⟩
def base2_185 : Nat := baseWord 2 185
theorem init2_185 : initialOK (boxAt 2 185) (cachedGrid 2 185) base2_185 = true ∧
    basicTree 2 185 base2_185 = true := by
  have h : (initialOK (boxAt 2 185) (cachedGrid 2 185) base2_185 &&
      basicTree 2 185 base2_185) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_185 : Prepared 2 185 := Or.inr ⟨base2_185,init2_185⟩
def base2_186 : Nat := baseWord 2 186
theorem init2_186 : initialOK (boxAt 2 186) (cachedGrid 2 186) base2_186 = true ∧
    basicTree 2 186 base2_186 = true := by
  have h : (initialOK (boxAt 2 186) (cachedGrid 2 186) base2_186 &&
      basicTree 2 186 base2_186) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_186 : Prepared 2 186 := Or.inr ⟨base2_186,init2_186⟩
def base2_187 : Nat := baseWord 2 187
theorem init2_187 : initialOK (boxAt 2 187) (cachedGrid 2 187) base2_187 = true ∧
    basicTree 2 187 base2_187 = true := by
  have h : (initialOK (boxAt 2 187) (cachedGrid 2 187) base2_187 &&
      basicTree 2 187 base2_187) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_187 : Prepared 2 187 := Or.inr ⟨base2_187,init2_187⟩
def base2_188 : Nat := baseWord 2 188
theorem init2_188 : initialOK (boxAt 2 188) (cachedGrid 2 188) base2_188 = true ∧
    basicTree 2 188 base2_188 = true := by
  have h : (initialOK (boxAt 2 188) (cachedGrid 2 188) base2_188 &&
      basicTree 2 188 base2_188) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_188 : Prepared 2 188 := Or.inr ⟨base2_188,init2_188⟩
def base2_189 : Nat := baseWord 2 189
theorem init2_189 : initialOK (boxAt 2 189) (cachedGrid 2 189) base2_189 = true ∧
    basicTree 2 189 base2_189 = true := by
  have h : (initialOK (boxAt 2 189) (cachedGrid 2 189) base2_189 &&
      basicTree 2 189 base2_189) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_189 : Prepared 2 189 := Or.inr ⟨base2_189,init2_189⟩
def base2_190 : Nat := baseWord 2 190
theorem init2_190 : initialOK (boxAt 2 190) (cachedGrid 2 190) base2_190 = true ∧
    basicTree 2 190 base2_190 = true := by
  have h : (initialOK (boxAt 2 190) (cachedGrid 2 190) base2_190 &&
      basicTree 2 190 base2_190) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_190 : Prepared 2 190 := Or.inr ⟨base2_190,init2_190⟩
def base2_191 : Nat := baseWord 2 191
theorem init2_191 : initialOK (boxAt 2 191) (cachedGrid 2 191) base2_191 = true ∧
    basicTree 2 191 base2_191 = true := by
  have h : (initialOK (boxAt 2 191) (cachedGrid 2 191) base2_191 &&
      basicTree 2 191 base2_191) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_191 : Prepared 2 191 := Or.inr ⟨base2_191,init2_191⟩

end Stage8Universal.D512
