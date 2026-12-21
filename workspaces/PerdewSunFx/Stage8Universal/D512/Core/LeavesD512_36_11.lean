import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base36_176 : Nat := baseWord 36 176
theorem init36_176 : initialOK (boxAt 36 176) (cachedGrid 36 176) base36_176 = true ∧
    basicTree 36 176 base36_176 = true := by
  have h : (initialOK (boxAt 36 176) (cachedGrid 36 176) base36_176 &&
      basicTree 36 176 base36_176) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_176 : Prepared 36 176 := Or.inr ⟨base36_176,init36_176⟩
def base36_177 : Nat := baseWord 36 177
theorem init36_177 : initialOK (boxAt 36 177) (cachedGrid 36 177) base36_177 = true ∧
    basicTree 36 177 base36_177 = true := by
  have h : (initialOK (boxAt 36 177) (cachedGrid 36 177) base36_177 &&
      basicTree 36 177 base36_177) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_177 : Prepared 36 177 := Or.inr ⟨base36_177,init36_177⟩
def base36_178 : Nat := baseWord 36 178
theorem init36_178 : initialOK (boxAt 36 178) (cachedGrid 36 178) base36_178 = true ∧
    basicTree 36 178 base36_178 = true := by
  have h : (initialOK (boxAt 36 178) (cachedGrid 36 178) base36_178 &&
      basicTree 36 178 base36_178) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_178 : Prepared 36 178 := Or.inr ⟨base36_178,init36_178⟩
def base36_179 : Nat := baseWord 36 179
theorem init36_179 : initialOK (boxAt 36 179) (cachedGrid 36 179) base36_179 = true ∧
    basicTree 36 179 base36_179 = true := by
  have h : (initialOK (boxAt 36 179) (cachedGrid 36 179) base36_179 &&
      basicTree 36 179 base36_179) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_179 : Prepared 36 179 := Or.inr ⟨base36_179,init36_179⟩
def base36_180 : Nat := baseWord 36 180
theorem init36_180 : initialOK (boxAt 36 180) (cachedGrid 36 180) base36_180 = true ∧
    basicTree 36 180 base36_180 = true := by
  have h : (initialOK (boxAt 36 180) (cachedGrid 36 180) base36_180 &&
      basicTree 36 180 base36_180) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_180 : Prepared 36 180 := Or.inr ⟨base36_180,init36_180⟩
def base36_181 : Nat := baseWord 36 181
theorem init36_181 : initialOK (boxAt 36 181) (cachedGrid 36 181) base36_181 = true ∧
    basicTree 36 181 base36_181 = true := by
  have h : (initialOK (boxAt 36 181) (cachedGrid 36 181) base36_181 &&
      basicTree 36 181 base36_181) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_181 : Prepared 36 181 := Or.inr ⟨base36_181,init36_181⟩
def base36_182 : Nat := baseWord 36 182
theorem init36_182 : initialOK (boxAt 36 182) (cachedGrid 36 182) base36_182 = true ∧
    basicTree 36 182 base36_182 = true := by
  have h : (initialOK (boxAt 36 182) (cachedGrid 36 182) base36_182 &&
      basicTree 36 182 base36_182) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_182 : Prepared 36 182 := Or.inr ⟨base36_182,init36_182⟩
def base36_183 : Nat := baseWord 36 183
theorem init36_183 : initialOK (boxAt 36 183) (cachedGrid 36 183) base36_183 = true ∧
    basicTree 36 183 base36_183 = true := by
  have h : (initialOK (boxAt 36 183) (cachedGrid 36 183) base36_183 &&
      basicTree 36 183 base36_183) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_183 : Prepared 36 183 := Or.inr ⟨base36_183,init36_183⟩
def base36_184 : Nat := baseWord 36 184
theorem init36_184 : initialOK (boxAt 36 184) (cachedGrid 36 184) base36_184 = true ∧
    basicTree 36 184 base36_184 = true := by
  have h : (initialOK (boxAt 36 184) (cachedGrid 36 184) base36_184 &&
      basicTree 36 184 base36_184) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_184 : Prepared 36 184 := Or.inr ⟨base36_184,init36_184⟩
def base36_185 : Nat := baseWord 36 185
theorem init36_185 : initialOK (boxAt 36 185) (cachedGrid 36 185) base36_185 = true ∧
    basicTree 36 185 base36_185 = true := by
  have h : (initialOK (boxAt 36 185) (cachedGrid 36 185) base36_185 &&
      basicTree 36 185 base36_185) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_185 : Prepared 36 185 := Or.inr ⟨base36_185,init36_185⟩
def base36_186 : Nat := baseWord 36 186
theorem init36_186 : initialOK (boxAt 36 186) (cachedGrid 36 186) base36_186 = true ∧
    basicTree 36 186 base36_186 = true := by
  have h : (initialOK (boxAt 36 186) (cachedGrid 36 186) base36_186 &&
      basicTree 36 186 base36_186) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_186 : Prepared 36 186 := Or.inr ⟨base36_186,init36_186⟩
def base36_187 : Nat := baseWord 36 187
theorem init36_187 : initialOK (boxAt 36 187) (cachedGrid 36 187) base36_187 = true ∧
    basicTree 36 187 base36_187 = true := by
  have h : (initialOK (boxAt 36 187) (cachedGrid 36 187) base36_187 &&
      basicTree 36 187 base36_187) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_187 : Prepared 36 187 := Or.inr ⟨base36_187,init36_187⟩
def base36_188 : Nat := baseWord 36 188
theorem init36_188 : initialOK (boxAt 36 188) (cachedGrid 36 188) base36_188 = true ∧
    basicTree 36 188 base36_188 = true := by
  have h : (initialOK (boxAt 36 188) (cachedGrid 36 188) base36_188 &&
      basicTree 36 188 base36_188) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_188 : Prepared 36 188 := Or.inr ⟨base36_188,init36_188⟩
def base36_189 : Nat := baseWord 36 189
theorem init36_189 : initialOK (boxAt 36 189) (cachedGrid 36 189) base36_189 = true ∧
    basicTree 36 189 base36_189 = true := by
  have h : (initialOK (boxAt 36 189) (cachedGrid 36 189) base36_189 &&
      basicTree 36 189 base36_189) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_189 : Prepared 36 189 := Or.inr ⟨base36_189,init36_189⟩
def base36_190 : Nat := baseWord 36 190
theorem init36_190 : initialOK (boxAt 36 190) (cachedGrid 36 190) base36_190 = true ∧
    basicTree 36 190 base36_190 = true := by
  have h : (initialOK (boxAt 36 190) (cachedGrid 36 190) base36_190 &&
      basicTree 36 190 base36_190) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_190 : Prepared 36 190 := Or.inr ⟨base36_190,init36_190⟩
def base36_191 : Nat := baseWord 36 191
theorem init36_191 : initialOK (boxAt 36 191) (cachedGrid 36 191) base36_191 = true ∧
    basicTree 36 191 base36_191 = true := by
  have h : (initialOK (boxAt 36 191) (cachedGrid 36 191) base36_191 &&
      basicTree 36 191 base36_191) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_191 : Prepared 36 191 := Or.inr ⟨base36_191,init36_191⟩

end Stage8Universal.D512
