import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base26_176 : Nat := baseWord 26 176
theorem init26_176 : initialOK (boxAt 26 176) (cachedGrid 26 176) base26_176 = true ∧
    basicTree 26 176 base26_176 = true := by
  have h : (initialOK (boxAt 26 176) (cachedGrid 26 176) base26_176 &&
      basicTree 26 176 base26_176) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_176 : Prepared 26 176 := Or.inr ⟨base26_176,init26_176⟩
def base26_177 : Nat := baseWord 26 177
theorem init26_177 : initialOK (boxAt 26 177) (cachedGrid 26 177) base26_177 = true ∧
    basicTree 26 177 base26_177 = true := by
  have h : (initialOK (boxAt 26 177) (cachedGrid 26 177) base26_177 &&
      basicTree 26 177 base26_177) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_177 : Prepared 26 177 := Or.inr ⟨base26_177,init26_177⟩
def base26_178 : Nat := baseWord 26 178
theorem init26_178 : initialOK (boxAt 26 178) (cachedGrid 26 178) base26_178 = true ∧
    basicTree 26 178 base26_178 = true := by
  have h : (initialOK (boxAt 26 178) (cachedGrid 26 178) base26_178 &&
      basicTree 26 178 base26_178) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_178 : Prepared 26 178 := Or.inr ⟨base26_178,init26_178⟩
def base26_179 : Nat := baseWord 26 179
theorem init26_179 : initialOK (boxAt 26 179) (cachedGrid 26 179) base26_179 = true ∧
    basicTree 26 179 base26_179 = true := by
  have h : (initialOK (boxAt 26 179) (cachedGrid 26 179) base26_179 &&
      basicTree 26 179 base26_179) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_179 : Prepared 26 179 := Or.inr ⟨base26_179,init26_179⟩
def base26_180 : Nat := baseWord 26 180
theorem init26_180 : initialOK (boxAt 26 180) (cachedGrid 26 180) base26_180 = true ∧
    basicTree 26 180 base26_180 = true := by
  have h : (initialOK (boxAt 26 180) (cachedGrid 26 180) base26_180 &&
      basicTree 26 180 base26_180) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_180 : Prepared 26 180 := Or.inr ⟨base26_180,init26_180⟩
def base26_181 : Nat := baseWord 26 181
theorem init26_181 : initialOK (boxAt 26 181) (cachedGrid 26 181) base26_181 = true ∧
    basicTree 26 181 base26_181 = true := by
  have h : (initialOK (boxAt 26 181) (cachedGrid 26 181) base26_181 &&
      basicTree 26 181 base26_181) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_181 : Prepared 26 181 := Or.inr ⟨base26_181,init26_181⟩
def base26_182 : Nat := baseWord 26 182
theorem init26_182 : initialOK (boxAt 26 182) (cachedGrid 26 182) base26_182 = true ∧
    basicTree 26 182 base26_182 = true := by
  have h : (initialOK (boxAt 26 182) (cachedGrid 26 182) base26_182 &&
      basicTree 26 182 base26_182) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_182 : Prepared 26 182 := Or.inr ⟨base26_182,init26_182⟩
def base26_183 : Nat := baseWord 26 183
theorem init26_183 : initialOK (boxAt 26 183) (cachedGrid 26 183) base26_183 = true ∧
    basicTree 26 183 base26_183 = true := by
  have h : (initialOK (boxAt 26 183) (cachedGrid 26 183) base26_183 &&
      basicTree 26 183 base26_183) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_183 : Prepared 26 183 := Or.inr ⟨base26_183,init26_183⟩
def base26_184 : Nat := baseWord 26 184
theorem init26_184 : initialOK (boxAt 26 184) (cachedGrid 26 184) base26_184 = true ∧
    basicTree 26 184 base26_184 = true := by
  have h : (initialOK (boxAt 26 184) (cachedGrid 26 184) base26_184 &&
      basicTree 26 184 base26_184) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_184 : Prepared 26 184 := Or.inr ⟨base26_184,init26_184⟩
def base26_185 : Nat := baseWord 26 185
theorem init26_185 : initialOK (boxAt 26 185) (cachedGrid 26 185) base26_185 = true ∧
    basicTree 26 185 base26_185 = true := by
  have h : (initialOK (boxAt 26 185) (cachedGrid 26 185) base26_185 &&
      basicTree 26 185 base26_185) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_185 : Prepared 26 185 := Or.inr ⟨base26_185,init26_185⟩
def base26_186 : Nat := baseWord 26 186
theorem init26_186 : initialOK (boxAt 26 186) (cachedGrid 26 186) base26_186 = true ∧
    basicTree 26 186 base26_186 = true := by
  have h : (initialOK (boxAt 26 186) (cachedGrid 26 186) base26_186 &&
      basicTree 26 186 base26_186) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_186 : Prepared 26 186 := Or.inr ⟨base26_186,init26_186⟩
def base26_187 : Nat := baseWord 26 187
theorem init26_187 : initialOK (boxAt 26 187) (cachedGrid 26 187) base26_187 = true ∧
    basicTree 26 187 base26_187 = true := by
  have h : (initialOK (boxAt 26 187) (cachedGrid 26 187) base26_187 &&
      basicTree 26 187 base26_187) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_187 : Prepared 26 187 := Or.inr ⟨base26_187,init26_187⟩
def base26_188 : Nat := baseWord 26 188
theorem init26_188 : initialOK (boxAt 26 188) (cachedGrid 26 188) base26_188 = true ∧
    basicTree 26 188 base26_188 = true := by
  have h : (initialOK (boxAt 26 188) (cachedGrid 26 188) base26_188 &&
      basicTree 26 188 base26_188) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_188 : Prepared 26 188 := Or.inr ⟨base26_188,init26_188⟩
def base26_189 : Nat := baseWord 26 189
theorem init26_189 : initialOK (boxAt 26 189) (cachedGrid 26 189) base26_189 = true ∧
    basicTree 26 189 base26_189 = true := by
  have h : (initialOK (boxAt 26 189) (cachedGrid 26 189) base26_189 &&
      basicTree 26 189 base26_189) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_189 : Prepared 26 189 := Or.inr ⟨base26_189,init26_189⟩
def base26_190 : Nat := baseWord 26 190
theorem init26_190 : initialOK (boxAt 26 190) (cachedGrid 26 190) base26_190 = true ∧
    basicTree 26 190 base26_190 = true := by
  have h : (initialOK (boxAt 26 190) (cachedGrid 26 190) base26_190 &&
      basicTree 26 190 base26_190) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_190 : Prepared 26 190 := Or.inr ⟨base26_190,init26_190⟩
def base26_191 : Nat := baseWord 26 191
theorem init26_191 : initialOK (boxAt 26 191) (cachedGrid 26 191) base26_191 = true ∧
    basicTree 26 191 base26_191 = true := by
  have h : (initialOK (boxAt 26 191) (cachedGrid 26 191) base26_191 &&
      basicTree 26 191 base26_191) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_191 : Prepared 26 191 := Or.inr ⟨base26_191,init26_191⟩

end Stage8Universal.D512
