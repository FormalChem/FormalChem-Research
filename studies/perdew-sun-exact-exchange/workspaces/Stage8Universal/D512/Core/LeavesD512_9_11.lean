import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_176 : Nat := baseWord 9 176
theorem init9_176 : initialOK (boxAt 9 176) (cachedGrid 9 176) base9_176 = true ∧
    basicTree 9 176 base9_176 = true := by
  have h : (initialOK (boxAt 9 176) (cachedGrid 9 176) base9_176 &&
      basicTree 9 176 base9_176) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_176 : Prepared 9 176 := Or.inr ⟨base9_176,init9_176⟩
def base9_177 : Nat := baseWord 9 177
theorem init9_177 : initialOK (boxAt 9 177) (cachedGrid 9 177) base9_177 = true ∧
    basicTree 9 177 base9_177 = true := by
  have h : (initialOK (boxAt 9 177) (cachedGrid 9 177) base9_177 &&
      basicTree 9 177 base9_177) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_177 : Prepared 9 177 := Or.inr ⟨base9_177,init9_177⟩
def base9_178 : Nat := baseWord 9 178
theorem init9_178 : initialOK (boxAt 9 178) (cachedGrid 9 178) base9_178 = true ∧
    basicTree 9 178 base9_178 = true := by
  have h : (initialOK (boxAt 9 178) (cachedGrid 9 178) base9_178 &&
      basicTree 9 178 base9_178) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_178 : Prepared 9 178 := Or.inr ⟨base9_178,init9_178⟩
def base9_179 : Nat := baseWord 9 179
theorem init9_179 : initialOK (boxAt 9 179) (cachedGrid 9 179) base9_179 = true ∧
    basicTree 9 179 base9_179 = true := by
  have h : (initialOK (boxAt 9 179) (cachedGrid 9 179) base9_179 &&
      basicTree 9 179 base9_179) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_179 : Prepared 9 179 := Or.inr ⟨base9_179,init9_179⟩
def base9_180 : Nat := baseWord 9 180
theorem init9_180 : initialOK (boxAt 9 180) (cachedGrid 9 180) base9_180 = true ∧
    basicTree 9 180 base9_180 = true := by
  have h : (initialOK (boxAt 9 180) (cachedGrid 9 180) base9_180 &&
      basicTree 9 180 base9_180) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_180 : Prepared 9 180 := Or.inr ⟨base9_180,init9_180⟩
def base9_181 : Nat := baseWord 9 181
theorem init9_181 : initialOK (boxAt 9 181) (cachedGrid 9 181) base9_181 = true ∧
    basicTree 9 181 base9_181 = true := by
  have h : (initialOK (boxAt 9 181) (cachedGrid 9 181) base9_181 &&
      basicTree 9 181 base9_181) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_181 : Prepared 9 181 := Or.inr ⟨base9_181,init9_181⟩
def base9_182 : Nat := baseWord 9 182
theorem init9_182 : initialOK (boxAt 9 182) (cachedGrid 9 182) base9_182 = true ∧
    basicTree 9 182 base9_182 = true := by
  have h : (initialOK (boxAt 9 182) (cachedGrid 9 182) base9_182 &&
      basicTree 9 182 base9_182) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_182 : Prepared 9 182 := Or.inr ⟨base9_182,init9_182⟩
def base9_183 : Nat := baseWord 9 183
theorem init9_183 : initialOK (boxAt 9 183) (cachedGrid 9 183) base9_183 = true ∧
    basicTree 9 183 base9_183 = true := by
  have h : (initialOK (boxAt 9 183) (cachedGrid 9 183) base9_183 &&
      basicTree 9 183 base9_183) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_183 : Prepared 9 183 := Or.inr ⟨base9_183,init9_183⟩
def base9_184 : Nat := baseWord 9 184
theorem init9_184 : initialOK (boxAt 9 184) (cachedGrid 9 184) base9_184 = true ∧
    basicTree 9 184 base9_184 = true := by
  have h : (initialOK (boxAt 9 184) (cachedGrid 9 184) base9_184 &&
      basicTree 9 184 base9_184) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_184 : Prepared 9 184 := Or.inr ⟨base9_184,init9_184⟩
def base9_185 : Nat := baseWord 9 185
theorem init9_185 : initialOK (boxAt 9 185) (cachedGrid 9 185) base9_185 = true ∧
    basicTree 9 185 base9_185 = true := by
  have h : (initialOK (boxAt 9 185) (cachedGrid 9 185) base9_185 &&
      basicTree 9 185 base9_185) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_185 : Prepared 9 185 := Or.inr ⟨base9_185,init9_185⟩
def base9_186 : Nat := baseWord 9 186
theorem init9_186 : initialOK (boxAt 9 186) (cachedGrid 9 186) base9_186 = true ∧
    basicTree 9 186 base9_186 = true := by
  have h : (initialOK (boxAt 9 186) (cachedGrid 9 186) base9_186 &&
      basicTree 9 186 base9_186) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_186 : Prepared 9 186 := Or.inr ⟨base9_186,init9_186⟩
def base9_187 : Nat := baseWord 9 187
theorem init9_187 : initialOK (boxAt 9 187) (cachedGrid 9 187) base9_187 = true ∧
    basicTree 9 187 base9_187 = true := by
  have h : (initialOK (boxAt 9 187) (cachedGrid 9 187) base9_187 &&
      basicTree 9 187 base9_187) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_187 : Prepared 9 187 := Or.inr ⟨base9_187,init9_187⟩
def base9_188 : Nat := baseWord 9 188
theorem init9_188 : initialOK (boxAt 9 188) (cachedGrid 9 188) base9_188 = true ∧
    basicTree 9 188 base9_188 = true := by
  have h : (initialOK (boxAt 9 188) (cachedGrid 9 188) base9_188 &&
      basicTree 9 188 base9_188) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_188 : Prepared 9 188 := Or.inr ⟨base9_188,init9_188⟩
def base9_189 : Nat := baseWord 9 189
theorem init9_189 : initialOK (boxAt 9 189) (cachedGrid 9 189) base9_189 = true ∧
    basicTree 9 189 base9_189 = true := by
  have h : (initialOK (boxAt 9 189) (cachedGrid 9 189) base9_189 &&
      basicTree 9 189 base9_189) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_189 : Prepared 9 189 := Or.inr ⟨base9_189,init9_189⟩
def base9_190 : Nat := baseWord 9 190
theorem init9_190 : initialOK (boxAt 9 190) (cachedGrid 9 190) base9_190 = true ∧
    basicTree 9 190 base9_190 = true := by
  have h : (initialOK (boxAt 9 190) (cachedGrid 9 190) base9_190 &&
      basicTree 9 190 base9_190) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_190 : Prepared 9 190 := Or.inr ⟨base9_190,init9_190⟩
def base9_191 : Nat := baseWord 9 191
theorem init9_191 : initialOK (boxAt 9 191) (cachedGrid 9 191) base9_191 = true ∧
    basicTree 9 191 base9_191 = true := by
  have h : (initialOK (boxAt 9 191) (cachedGrid 9 191) base9_191 &&
      basicTree 9 191 base9_191) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_191 : Prepared 9 191 := Or.inr ⟨base9_191,init9_191⟩

end Stage8Universal.D512
