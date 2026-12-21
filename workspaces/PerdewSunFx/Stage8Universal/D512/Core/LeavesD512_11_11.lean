import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_176 : Nat := baseWord 11 176
theorem init11_176 : initialOK (boxAt 11 176) (cachedGrid 11 176) base11_176 = true ∧
    basicTree 11 176 base11_176 = true := by
  have h : (initialOK (boxAt 11 176) (cachedGrid 11 176) base11_176 &&
      basicTree 11 176 base11_176) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_176 : Prepared 11 176 := Or.inr ⟨base11_176,init11_176⟩
def base11_177 : Nat := baseWord 11 177
theorem init11_177 : initialOK (boxAt 11 177) (cachedGrid 11 177) base11_177 = true ∧
    basicTree 11 177 base11_177 = true := by
  have h : (initialOK (boxAt 11 177) (cachedGrid 11 177) base11_177 &&
      basicTree 11 177 base11_177) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_177 : Prepared 11 177 := Or.inr ⟨base11_177,init11_177⟩
def base11_178 : Nat := baseWord 11 178
theorem init11_178 : initialOK (boxAt 11 178) (cachedGrid 11 178) base11_178 = true ∧
    basicTree 11 178 base11_178 = true := by
  have h : (initialOK (boxAt 11 178) (cachedGrid 11 178) base11_178 &&
      basicTree 11 178 base11_178) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_178 : Prepared 11 178 := Or.inr ⟨base11_178,init11_178⟩
def base11_179 : Nat := baseWord 11 179
theorem init11_179 : initialOK (boxAt 11 179) (cachedGrid 11 179) base11_179 = true ∧
    basicTree 11 179 base11_179 = true := by
  have h : (initialOK (boxAt 11 179) (cachedGrid 11 179) base11_179 &&
      basicTree 11 179 base11_179) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_179 : Prepared 11 179 := Or.inr ⟨base11_179,init11_179⟩
def base11_180 : Nat := baseWord 11 180
theorem init11_180 : initialOK (boxAt 11 180) (cachedGrid 11 180) base11_180 = true ∧
    basicTree 11 180 base11_180 = true := by
  have h : (initialOK (boxAt 11 180) (cachedGrid 11 180) base11_180 &&
      basicTree 11 180 base11_180) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_180 : Prepared 11 180 := Or.inr ⟨base11_180,init11_180⟩
def base11_181 : Nat := baseWord 11 181
theorem init11_181 : initialOK (boxAt 11 181) (cachedGrid 11 181) base11_181 = true ∧
    basicTree 11 181 base11_181 = true := by
  have h : (initialOK (boxAt 11 181) (cachedGrid 11 181) base11_181 &&
      basicTree 11 181 base11_181) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_181 : Prepared 11 181 := Or.inr ⟨base11_181,init11_181⟩
def base11_182 : Nat := baseWord 11 182
theorem init11_182 : initialOK (boxAt 11 182) (cachedGrid 11 182) base11_182 = true ∧
    basicTree 11 182 base11_182 = true := by
  have h : (initialOK (boxAt 11 182) (cachedGrid 11 182) base11_182 &&
      basicTree 11 182 base11_182) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_182 : Prepared 11 182 := Or.inr ⟨base11_182,init11_182⟩
def base11_183 : Nat := baseWord 11 183
theorem init11_183 : initialOK (boxAt 11 183) (cachedGrid 11 183) base11_183 = true ∧
    basicTree 11 183 base11_183 = true := by
  have h : (initialOK (boxAt 11 183) (cachedGrid 11 183) base11_183 &&
      basicTree 11 183 base11_183) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_183 : Prepared 11 183 := Or.inr ⟨base11_183,init11_183⟩
def base11_184 : Nat := baseWord 11 184
theorem init11_184 : initialOK (boxAt 11 184) (cachedGrid 11 184) base11_184 = true ∧
    basicTree 11 184 base11_184 = true := by
  have h : (initialOK (boxAt 11 184) (cachedGrid 11 184) base11_184 &&
      basicTree 11 184 base11_184) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_184 : Prepared 11 184 := Or.inr ⟨base11_184,init11_184⟩
def base11_185 : Nat := baseWord 11 185
theorem init11_185 : initialOK (boxAt 11 185) (cachedGrid 11 185) base11_185 = true ∧
    basicTree 11 185 base11_185 = true := by
  have h : (initialOK (boxAt 11 185) (cachedGrid 11 185) base11_185 &&
      basicTree 11 185 base11_185) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_185 : Prepared 11 185 := Or.inr ⟨base11_185,init11_185⟩
def base11_186 : Nat := baseWord 11 186
theorem init11_186 : initialOK (boxAt 11 186) (cachedGrid 11 186) base11_186 = true ∧
    basicTree 11 186 base11_186 = true := by
  have h : (initialOK (boxAt 11 186) (cachedGrid 11 186) base11_186 &&
      basicTree 11 186 base11_186) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_186 : Prepared 11 186 := Or.inr ⟨base11_186,init11_186⟩
def base11_187 : Nat := baseWord 11 187
theorem init11_187 : initialOK (boxAt 11 187) (cachedGrid 11 187) base11_187 = true ∧
    basicTree 11 187 base11_187 = true := by
  have h : (initialOK (boxAt 11 187) (cachedGrid 11 187) base11_187 &&
      basicTree 11 187 base11_187) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_187 : Prepared 11 187 := Or.inr ⟨base11_187,init11_187⟩
def base11_188 : Nat := baseWord 11 188
theorem init11_188 : initialOK (boxAt 11 188) (cachedGrid 11 188) base11_188 = true ∧
    basicTree 11 188 base11_188 = true := by
  have h : (initialOK (boxAt 11 188) (cachedGrid 11 188) base11_188 &&
      basicTree 11 188 base11_188) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_188 : Prepared 11 188 := Or.inr ⟨base11_188,init11_188⟩
def base11_189 : Nat := baseWord 11 189
theorem init11_189 : initialOK (boxAt 11 189) (cachedGrid 11 189) base11_189 = true ∧
    basicTree 11 189 base11_189 = true := by
  have h : (initialOK (boxAt 11 189) (cachedGrid 11 189) base11_189 &&
      basicTree 11 189 base11_189) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_189 : Prepared 11 189 := Or.inr ⟨base11_189,init11_189⟩
def base11_190 : Nat := baseWord 11 190
theorem init11_190 : initialOK (boxAt 11 190) (cachedGrid 11 190) base11_190 = true ∧
    basicTree 11 190 base11_190 = true := by
  have h : (initialOK (boxAt 11 190) (cachedGrid 11 190) base11_190 &&
      basicTree 11 190 base11_190) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_190 : Prepared 11 190 := Or.inr ⟨base11_190,init11_190⟩
def base11_191 : Nat := baseWord 11 191
theorem init11_191 : initialOK (boxAt 11 191) (cachedGrid 11 191) base11_191 = true ∧
    basicTree 11 191 base11_191 = true := by
  have h : (initialOK (boxAt 11 191) (cachedGrid 11 191) base11_191 &&
      basicTree 11 191 base11_191) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_191 : Prepared 11 191 := Or.inr ⟨base11_191,init11_191⟩

end Stage8Universal.D512
