import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_176 : Nat := baseWord 5 176
theorem init5_176 : initialOK (boxAt 5 176) (cachedGrid 5 176) base5_176 = true ∧
    basicTree 5 176 base5_176 = true := by
  have h : (initialOK (boxAt 5 176) (cachedGrid 5 176) base5_176 &&
      basicTree 5 176 base5_176) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_176 : Prepared 5 176 := Or.inr ⟨base5_176,init5_176⟩
def base5_177 : Nat := baseWord 5 177
theorem init5_177 : initialOK (boxAt 5 177) (cachedGrid 5 177) base5_177 = true ∧
    basicTree 5 177 base5_177 = true := by
  have h : (initialOK (boxAt 5 177) (cachedGrid 5 177) base5_177 &&
      basicTree 5 177 base5_177) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_177 : Prepared 5 177 := Or.inr ⟨base5_177,init5_177⟩
def base5_178 : Nat := baseWord 5 178
theorem init5_178 : initialOK (boxAt 5 178) (cachedGrid 5 178) base5_178 = true ∧
    basicTree 5 178 base5_178 = true := by
  have h : (initialOK (boxAt 5 178) (cachedGrid 5 178) base5_178 &&
      basicTree 5 178 base5_178) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_178 : Prepared 5 178 := Or.inr ⟨base5_178,init5_178⟩
def base5_179 : Nat := baseWord 5 179
theorem init5_179 : initialOK (boxAt 5 179) (cachedGrid 5 179) base5_179 = true ∧
    basicTree 5 179 base5_179 = true := by
  have h : (initialOK (boxAt 5 179) (cachedGrid 5 179) base5_179 &&
      basicTree 5 179 base5_179) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_179 : Prepared 5 179 := Or.inr ⟨base5_179,init5_179⟩
def base5_180 : Nat := baseWord 5 180
theorem init5_180 : initialOK (boxAt 5 180) (cachedGrid 5 180) base5_180 = true ∧
    basicTree 5 180 base5_180 = true := by
  have h : (initialOK (boxAt 5 180) (cachedGrid 5 180) base5_180 &&
      basicTree 5 180 base5_180) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_180 : Prepared 5 180 := Or.inr ⟨base5_180,init5_180⟩
def base5_181 : Nat := baseWord 5 181
theorem init5_181 : initialOK (boxAt 5 181) (cachedGrid 5 181) base5_181 = true ∧
    basicTree 5 181 base5_181 = true := by
  have h : (initialOK (boxAt 5 181) (cachedGrid 5 181) base5_181 &&
      basicTree 5 181 base5_181) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_181 : Prepared 5 181 := Or.inr ⟨base5_181,init5_181⟩
def base5_182 : Nat := baseWord 5 182
theorem init5_182 : initialOK (boxAt 5 182) (cachedGrid 5 182) base5_182 = true ∧
    basicTree 5 182 base5_182 = true := by
  have h : (initialOK (boxAt 5 182) (cachedGrid 5 182) base5_182 &&
      basicTree 5 182 base5_182) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_182 : Prepared 5 182 := Or.inr ⟨base5_182,init5_182⟩
def base5_183 : Nat := baseWord 5 183
theorem init5_183 : initialOK (boxAt 5 183) (cachedGrid 5 183) base5_183 = true ∧
    basicTree 5 183 base5_183 = true := by
  have h : (initialOK (boxAt 5 183) (cachedGrid 5 183) base5_183 &&
      basicTree 5 183 base5_183) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_183 : Prepared 5 183 := Or.inr ⟨base5_183,init5_183⟩
def base5_184 : Nat := baseWord 5 184
theorem init5_184 : initialOK (boxAt 5 184) (cachedGrid 5 184) base5_184 = true ∧
    basicTree 5 184 base5_184 = true := by
  have h : (initialOK (boxAt 5 184) (cachedGrid 5 184) base5_184 &&
      basicTree 5 184 base5_184) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_184 : Prepared 5 184 := Or.inr ⟨base5_184,init5_184⟩
def base5_185 : Nat := baseWord 5 185
theorem init5_185 : initialOK (boxAt 5 185) (cachedGrid 5 185) base5_185 = true ∧
    basicTree 5 185 base5_185 = true := by
  have h : (initialOK (boxAt 5 185) (cachedGrid 5 185) base5_185 &&
      basicTree 5 185 base5_185) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_185 : Prepared 5 185 := Or.inr ⟨base5_185,init5_185⟩
def base5_186 : Nat := baseWord 5 186
theorem init5_186 : initialOK (boxAt 5 186) (cachedGrid 5 186) base5_186 = true ∧
    basicTree 5 186 base5_186 = true := by
  have h : (initialOK (boxAt 5 186) (cachedGrid 5 186) base5_186 &&
      basicTree 5 186 base5_186) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_186 : Prepared 5 186 := Or.inr ⟨base5_186,init5_186⟩
def base5_187 : Nat := baseWord 5 187
theorem init5_187 : initialOK (boxAt 5 187) (cachedGrid 5 187) base5_187 = true ∧
    basicTree 5 187 base5_187 = true := by
  have h : (initialOK (boxAt 5 187) (cachedGrid 5 187) base5_187 &&
      basicTree 5 187 base5_187) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_187 : Prepared 5 187 := Or.inr ⟨base5_187,init5_187⟩
def base5_188 : Nat := baseWord 5 188
theorem init5_188 : initialOK (boxAt 5 188) (cachedGrid 5 188) base5_188 = true ∧
    basicTree 5 188 base5_188 = true := by
  have h : (initialOK (boxAt 5 188) (cachedGrid 5 188) base5_188 &&
      basicTree 5 188 base5_188) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_188 : Prepared 5 188 := Or.inr ⟨base5_188,init5_188⟩
def base5_189 : Nat := baseWord 5 189
theorem init5_189 : initialOK (boxAt 5 189) (cachedGrid 5 189) base5_189 = true ∧
    basicTree 5 189 base5_189 = true := by
  have h : (initialOK (boxAt 5 189) (cachedGrid 5 189) base5_189 &&
      basicTree 5 189 base5_189) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_189 : Prepared 5 189 := Or.inr ⟨base5_189,init5_189⟩
def base5_190 : Nat := baseWord 5 190
theorem init5_190 : initialOK (boxAt 5 190) (cachedGrid 5 190) base5_190 = true ∧
    basicTree 5 190 base5_190 = true := by
  have h : (initialOK (boxAt 5 190) (cachedGrid 5 190) base5_190 &&
      basicTree 5 190 base5_190) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_190 : Prepared 5 190 := Or.inr ⟨base5_190,init5_190⟩
def base5_191 : Nat := baseWord 5 191
theorem init5_191 : initialOK (boxAt 5 191) (cachedGrid 5 191) base5_191 = true ∧
    basicTree 5 191 base5_191 = true := by
  have h : (initialOK (boxAt 5 191) (cachedGrid 5 191) base5_191 &&
      basicTree 5 191 base5_191) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_191 : Prepared 5 191 := Or.inr ⟨base5_191,init5_191⟩

end Stage8Universal.D512
