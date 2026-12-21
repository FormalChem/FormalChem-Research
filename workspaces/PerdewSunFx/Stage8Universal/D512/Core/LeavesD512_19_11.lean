import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base19_176 : Nat := baseWord 19 176
theorem init19_176 : initialOK (boxAt 19 176) (cachedGrid 19 176) base19_176 = true ∧
    basicTree 19 176 base19_176 = true := by
  have h : (initialOK (boxAt 19 176) (cachedGrid 19 176) base19_176 &&
      basicTree 19 176 base19_176) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_176 : Prepared 19 176 := Or.inr ⟨base19_176,init19_176⟩
def base19_177 : Nat := baseWord 19 177
theorem init19_177 : initialOK (boxAt 19 177) (cachedGrid 19 177) base19_177 = true ∧
    basicTree 19 177 base19_177 = true := by
  have h : (initialOK (boxAt 19 177) (cachedGrid 19 177) base19_177 &&
      basicTree 19 177 base19_177) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_177 : Prepared 19 177 := Or.inr ⟨base19_177,init19_177⟩
def base19_178 : Nat := baseWord 19 178
theorem init19_178 : initialOK (boxAt 19 178) (cachedGrid 19 178) base19_178 = true ∧
    basicTree 19 178 base19_178 = true := by
  have h : (initialOK (boxAt 19 178) (cachedGrid 19 178) base19_178 &&
      basicTree 19 178 base19_178) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_178 : Prepared 19 178 := Or.inr ⟨base19_178,init19_178⟩
def base19_179 : Nat := baseWord 19 179
theorem init19_179 : initialOK (boxAt 19 179) (cachedGrid 19 179) base19_179 = true ∧
    basicTree 19 179 base19_179 = true := by
  have h : (initialOK (boxAt 19 179) (cachedGrid 19 179) base19_179 &&
      basicTree 19 179 base19_179) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_179 : Prepared 19 179 := Or.inr ⟨base19_179,init19_179⟩
def base19_180 : Nat := baseWord 19 180
theorem init19_180 : initialOK (boxAt 19 180) (cachedGrid 19 180) base19_180 = true ∧
    basicTree 19 180 base19_180 = true := by
  have h : (initialOK (boxAt 19 180) (cachedGrid 19 180) base19_180 &&
      basicTree 19 180 base19_180) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_180 : Prepared 19 180 := Or.inr ⟨base19_180,init19_180⟩
def base19_181 : Nat := baseWord 19 181
theorem init19_181 : initialOK (boxAt 19 181) (cachedGrid 19 181) base19_181 = true ∧
    basicTree 19 181 base19_181 = true := by
  have h : (initialOK (boxAt 19 181) (cachedGrid 19 181) base19_181 &&
      basicTree 19 181 base19_181) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_181 : Prepared 19 181 := Or.inr ⟨base19_181,init19_181⟩
def base19_182 : Nat := baseWord 19 182
theorem init19_182 : initialOK (boxAt 19 182) (cachedGrid 19 182) base19_182 = true ∧
    basicTree 19 182 base19_182 = true := by
  have h : (initialOK (boxAt 19 182) (cachedGrid 19 182) base19_182 &&
      basicTree 19 182 base19_182) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_182 : Prepared 19 182 := Or.inr ⟨base19_182,init19_182⟩
def base19_183 : Nat := baseWord 19 183
theorem init19_183 : initialOK (boxAt 19 183) (cachedGrid 19 183) base19_183 = true ∧
    basicTree 19 183 base19_183 = true := by
  have h : (initialOK (boxAt 19 183) (cachedGrid 19 183) base19_183 &&
      basicTree 19 183 base19_183) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_183 : Prepared 19 183 := Or.inr ⟨base19_183,init19_183⟩
def base19_184 : Nat := baseWord 19 184
theorem init19_184 : initialOK (boxAt 19 184) (cachedGrid 19 184) base19_184 = true ∧
    basicTree 19 184 base19_184 = true := by
  have h : (initialOK (boxAt 19 184) (cachedGrid 19 184) base19_184 &&
      basicTree 19 184 base19_184) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_184 : Prepared 19 184 := Or.inr ⟨base19_184,init19_184⟩
def base19_185 : Nat := baseWord 19 185
theorem init19_185 : initialOK (boxAt 19 185) (cachedGrid 19 185) base19_185 = true ∧
    basicTree 19 185 base19_185 = true := by
  have h : (initialOK (boxAt 19 185) (cachedGrid 19 185) base19_185 &&
      basicTree 19 185 base19_185) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_185 : Prepared 19 185 := Or.inr ⟨base19_185,init19_185⟩
def base19_186 : Nat := baseWord 19 186
theorem init19_186 : initialOK (boxAt 19 186) (cachedGrid 19 186) base19_186 = true ∧
    basicTree 19 186 base19_186 = true := by
  have h : (initialOK (boxAt 19 186) (cachedGrid 19 186) base19_186 &&
      basicTree 19 186 base19_186) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_186 : Prepared 19 186 := Or.inr ⟨base19_186,init19_186⟩
def base19_187 : Nat := baseWord 19 187
theorem init19_187 : initialOK (boxAt 19 187) (cachedGrid 19 187) base19_187 = true ∧
    basicTree 19 187 base19_187 = true := by
  have h : (initialOK (boxAt 19 187) (cachedGrid 19 187) base19_187 &&
      basicTree 19 187 base19_187) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_187 : Prepared 19 187 := Or.inr ⟨base19_187,init19_187⟩
def base19_188 : Nat := baseWord 19 188
theorem init19_188 : initialOK (boxAt 19 188) (cachedGrid 19 188) base19_188 = true ∧
    basicTree 19 188 base19_188 = true := by
  have h : (initialOK (boxAt 19 188) (cachedGrid 19 188) base19_188 &&
      basicTree 19 188 base19_188) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_188 : Prepared 19 188 := Or.inr ⟨base19_188,init19_188⟩
def base19_189 : Nat := baseWord 19 189
theorem init19_189 : initialOK (boxAt 19 189) (cachedGrid 19 189) base19_189 = true ∧
    basicTree 19 189 base19_189 = true := by
  have h : (initialOK (boxAt 19 189) (cachedGrid 19 189) base19_189 &&
      basicTree 19 189 base19_189) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_189 : Prepared 19 189 := Or.inr ⟨base19_189,init19_189⟩
def base19_190 : Nat := baseWord 19 190
theorem init19_190 : initialOK (boxAt 19 190) (cachedGrid 19 190) base19_190 = true ∧
    basicTree 19 190 base19_190 = true := by
  have h : (initialOK (boxAt 19 190) (cachedGrid 19 190) base19_190 &&
      basicTree 19 190 base19_190) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_190 : Prepared 19 190 := Or.inr ⟨base19_190,init19_190⟩
def base19_191 : Nat := baseWord 19 191
theorem init19_191 : initialOK (boxAt 19 191) (cachedGrid 19 191) base19_191 = true ∧
    basicTree 19 191 base19_191 = true := by
  have h : (initialOK (boxAt 19 191) (cachedGrid 19 191) base19_191 &&
      basicTree 19 191 base19_191) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_191 : Prepared 19 191 := Or.inr ⟨base19_191,init19_191⟩

end Stage8Universal.D512
