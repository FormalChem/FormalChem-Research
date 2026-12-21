import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_176 : Nat := baseWord 17 176
theorem init17_176 : initialOK (boxAt 17 176) (cachedGrid 17 176) base17_176 = true ∧
    basicTree 17 176 base17_176 = true := by
  have h : (initialOK (boxAt 17 176) (cachedGrid 17 176) base17_176 &&
      basicTree 17 176 base17_176) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_176 : Prepared 17 176 := Or.inr ⟨base17_176,init17_176⟩
def base17_177 : Nat := baseWord 17 177
theorem init17_177 : initialOK (boxAt 17 177) (cachedGrid 17 177) base17_177 = true ∧
    basicTree 17 177 base17_177 = true := by
  have h : (initialOK (boxAt 17 177) (cachedGrid 17 177) base17_177 &&
      basicTree 17 177 base17_177) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_177 : Prepared 17 177 := Or.inr ⟨base17_177,init17_177⟩
def base17_178 : Nat := baseWord 17 178
theorem init17_178 : initialOK (boxAt 17 178) (cachedGrid 17 178) base17_178 = true ∧
    basicTree 17 178 base17_178 = true := by
  have h : (initialOK (boxAt 17 178) (cachedGrid 17 178) base17_178 &&
      basicTree 17 178 base17_178) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_178 : Prepared 17 178 := Or.inr ⟨base17_178,init17_178⟩
def base17_179 : Nat := baseWord 17 179
theorem init17_179 : initialOK (boxAt 17 179) (cachedGrid 17 179) base17_179 = true ∧
    basicTree 17 179 base17_179 = true := by
  have h : (initialOK (boxAt 17 179) (cachedGrid 17 179) base17_179 &&
      basicTree 17 179 base17_179) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_179 : Prepared 17 179 := Or.inr ⟨base17_179,init17_179⟩
def base17_180 : Nat := baseWord 17 180
theorem init17_180 : initialOK (boxAt 17 180) (cachedGrid 17 180) base17_180 = true ∧
    basicTree 17 180 base17_180 = true := by
  have h : (initialOK (boxAt 17 180) (cachedGrid 17 180) base17_180 &&
      basicTree 17 180 base17_180) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_180 : Prepared 17 180 := Or.inr ⟨base17_180,init17_180⟩
def base17_181 : Nat := baseWord 17 181
theorem init17_181 : initialOK (boxAt 17 181) (cachedGrid 17 181) base17_181 = true ∧
    basicTree 17 181 base17_181 = true := by
  have h : (initialOK (boxAt 17 181) (cachedGrid 17 181) base17_181 &&
      basicTree 17 181 base17_181) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_181 : Prepared 17 181 := Or.inr ⟨base17_181,init17_181⟩
def base17_182 : Nat := baseWord 17 182
theorem init17_182 : initialOK (boxAt 17 182) (cachedGrid 17 182) base17_182 = true ∧
    basicTree 17 182 base17_182 = true := by
  have h : (initialOK (boxAt 17 182) (cachedGrid 17 182) base17_182 &&
      basicTree 17 182 base17_182) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_182 : Prepared 17 182 := Or.inr ⟨base17_182,init17_182⟩
def base17_183 : Nat := baseWord 17 183
theorem init17_183 : initialOK (boxAt 17 183) (cachedGrid 17 183) base17_183 = true ∧
    basicTree 17 183 base17_183 = true := by
  have h : (initialOK (boxAt 17 183) (cachedGrid 17 183) base17_183 &&
      basicTree 17 183 base17_183) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_183 : Prepared 17 183 := Or.inr ⟨base17_183,init17_183⟩
def base17_184 : Nat := baseWord 17 184
theorem init17_184 : initialOK (boxAt 17 184) (cachedGrid 17 184) base17_184 = true ∧
    basicTree 17 184 base17_184 = true := by
  have h : (initialOK (boxAt 17 184) (cachedGrid 17 184) base17_184 &&
      basicTree 17 184 base17_184) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_184 : Prepared 17 184 := Or.inr ⟨base17_184,init17_184⟩
def base17_185 : Nat := baseWord 17 185
theorem init17_185 : initialOK (boxAt 17 185) (cachedGrid 17 185) base17_185 = true ∧
    basicTree 17 185 base17_185 = true := by
  have h : (initialOK (boxAt 17 185) (cachedGrid 17 185) base17_185 &&
      basicTree 17 185 base17_185) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_185 : Prepared 17 185 := Or.inr ⟨base17_185,init17_185⟩
def base17_186 : Nat := baseWord 17 186
theorem init17_186 : initialOK (boxAt 17 186) (cachedGrid 17 186) base17_186 = true ∧
    basicTree 17 186 base17_186 = true := by
  have h : (initialOK (boxAt 17 186) (cachedGrid 17 186) base17_186 &&
      basicTree 17 186 base17_186) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_186 : Prepared 17 186 := Or.inr ⟨base17_186,init17_186⟩
def base17_187 : Nat := baseWord 17 187
theorem init17_187 : initialOK (boxAt 17 187) (cachedGrid 17 187) base17_187 = true ∧
    basicTree 17 187 base17_187 = true := by
  have h : (initialOK (boxAt 17 187) (cachedGrid 17 187) base17_187 &&
      basicTree 17 187 base17_187) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_187 : Prepared 17 187 := Or.inr ⟨base17_187,init17_187⟩
def base17_188 : Nat := baseWord 17 188
theorem init17_188 : initialOK (boxAt 17 188) (cachedGrid 17 188) base17_188 = true ∧
    basicTree 17 188 base17_188 = true := by
  have h : (initialOK (boxAt 17 188) (cachedGrid 17 188) base17_188 &&
      basicTree 17 188 base17_188) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_188 : Prepared 17 188 := Or.inr ⟨base17_188,init17_188⟩
def base17_189 : Nat := baseWord 17 189
theorem init17_189 : initialOK (boxAt 17 189) (cachedGrid 17 189) base17_189 = true ∧
    basicTree 17 189 base17_189 = true := by
  have h : (initialOK (boxAt 17 189) (cachedGrid 17 189) base17_189 &&
      basicTree 17 189 base17_189) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_189 : Prepared 17 189 := Or.inr ⟨base17_189,init17_189⟩
def base17_190 : Nat := baseWord 17 190
theorem init17_190 : initialOK (boxAt 17 190) (cachedGrid 17 190) base17_190 = true ∧
    basicTree 17 190 base17_190 = true := by
  have h : (initialOK (boxAt 17 190) (cachedGrid 17 190) base17_190 &&
      basicTree 17 190 base17_190) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_190 : Prepared 17 190 := Or.inr ⟨base17_190,init17_190⟩
def base17_191 : Nat := baseWord 17 191
theorem init17_191 : initialOK (boxAt 17 191) (cachedGrid 17 191) base17_191 = true ∧
    basicTree 17 191 base17_191 = true := by
  have h : (initialOK (boxAt 17 191) (cachedGrid 17 191) base17_191 &&
      basicTree 17 191 base17_191) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_191 : Prepared 17 191 := Or.inr ⟨base17_191,init17_191⟩

end Stage8Universal.D512
