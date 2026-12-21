import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_176 : Nat := baseWord 7 176
theorem init7_176 : initialOK (boxAt 7 176) (cachedGrid 7 176) base7_176 = true ∧
    basicTree 7 176 base7_176 = true := by
  have h : (initialOK (boxAt 7 176) (cachedGrid 7 176) base7_176 &&
      basicTree 7 176 base7_176) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_176 : Prepared 7 176 := Or.inr ⟨base7_176,init7_176⟩
def base7_177 : Nat := baseWord 7 177
theorem init7_177 : initialOK (boxAt 7 177) (cachedGrid 7 177) base7_177 = true ∧
    basicTree 7 177 base7_177 = true := by
  have h : (initialOK (boxAt 7 177) (cachedGrid 7 177) base7_177 &&
      basicTree 7 177 base7_177) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_177 : Prepared 7 177 := Or.inr ⟨base7_177,init7_177⟩
def base7_178 : Nat := baseWord 7 178
theorem init7_178 : initialOK (boxAt 7 178) (cachedGrid 7 178) base7_178 = true ∧
    basicTree 7 178 base7_178 = true := by
  have h : (initialOK (boxAt 7 178) (cachedGrid 7 178) base7_178 &&
      basicTree 7 178 base7_178) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_178 : Prepared 7 178 := Or.inr ⟨base7_178,init7_178⟩
def base7_179 : Nat := baseWord 7 179
theorem init7_179 : initialOK (boxAt 7 179) (cachedGrid 7 179) base7_179 = true ∧
    basicTree 7 179 base7_179 = true := by
  have h : (initialOK (boxAt 7 179) (cachedGrid 7 179) base7_179 &&
      basicTree 7 179 base7_179) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_179 : Prepared 7 179 := Or.inr ⟨base7_179,init7_179⟩
def base7_180 : Nat := baseWord 7 180
theorem init7_180 : initialOK (boxAt 7 180) (cachedGrid 7 180) base7_180 = true ∧
    basicTree 7 180 base7_180 = true := by
  have h : (initialOK (boxAt 7 180) (cachedGrid 7 180) base7_180 &&
      basicTree 7 180 base7_180) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_180 : Prepared 7 180 := Or.inr ⟨base7_180,init7_180⟩
def base7_181 : Nat := baseWord 7 181
theorem init7_181 : initialOK (boxAt 7 181) (cachedGrid 7 181) base7_181 = true ∧
    basicTree 7 181 base7_181 = true := by
  have h : (initialOK (boxAt 7 181) (cachedGrid 7 181) base7_181 &&
      basicTree 7 181 base7_181) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_181 : Prepared 7 181 := Or.inr ⟨base7_181,init7_181⟩
def base7_182 : Nat := baseWord 7 182
theorem init7_182 : initialOK (boxAt 7 182) (cachedGrid 7 182) base7_182 = true ∧
    basicTree 7 182 base7_182 = true := by
  have h : (initialOK (boxAt 7 182) (cachedGrid 7 182) base7_182 &&
      basicTree 7 182 base7_182) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_182 : Prepared 7 182 := Or.inr ⟨base7_182,init7_182⟩
def base7_183 : Nat := baseWord 7 183
theorem init7_183 : initialOK (boxAt 7 183) (cachedGrid 7 183) base7_183 = true ∧
    basicTree 7 183 base7_183 = true := by
  have h : (initialOK (boxAt 7 183) (cachedGrid 7 183) base7_183 &&
      basicTree 7 183 base7_183) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_183 : Prepared 7 183 := Or.inr ⟨base7_183,init7_183⟩
def base7_184 : Nat := baseWord 7 184
theorem init7_184 : initialOK (boxAt 7 184) (cachedGrid 7 184) base7_184 = true ∧
    basicTree 7 184 base7_184 = true := by
  have h : (initialOK (boxAt 7 184) (cachedGrid 7 184) base7_184 &&
      basicTree 7 184 base7_184) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_184 : Prepared 7 184 := Or.inr ⟨base7_184,init7_184⟩
def base7_185 : Nat := baseWord 7 185
theorem init7_185 : initialOK (boxAt 7 185) (cachedGrid 7 185) base7_185 = true ∧
    basicTree 7 185 base7_185 = true := by
  have h : (initialOK (boxAt 7 185) (cachedGrid 7 185) base7_185 &&
      basicTree 7 185 base7_185) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_185 : Prepared 7 185 := Or.inr ⟨base7_185,init7_185⟩
def base7_186 : Nat := baseWord 7 186
theorem init7_186 : initialOK (boxAt 7 186) (cachedGrid 7 186) base7_186 = true ∧
    basicTree 7 186 base7_186 = true := by
  have h : (initialOK (boxAt 7 186) (cachedGrid 7 186) base7_186 &&
      basicTree 7 186 base7_186) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_186 : Prepared 7 186 := Or.inr ⟨base7_186,init7_186⟩
def base7_187 : Nat := baseWord 7 187
theorem init7_187 : initialOK (boxAt 7 187) (cachedGrid 7 187) base7_187 = true ∧
    basicTree 7 187 base7_187 = true := by
  have h : (initialOK (boxAt 7 187) (cachedGrid 7 187) base7_187 &&
      basicTree 7 187 base7_187) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_187 : Prepared 7 187 := Or.inr ⟨base7_187,init7_187⟩
def base7_188 : Nat := baseWord 7 188
theorem init7_188 : initialOK (boxAt 7 188) (cachedGrid 7 188) base7_188 = true ∧
    basicTree 7 188 base7_188 = true := by
  have h : (initialOK (boxAt 7 188) (cachedGrid 7 188) base7_188 &&
      basicTree 7 188 base7_188) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_188 : Prepared 7 188 := Or.inr ⟨base7_188,init7_188⟩
def base7_189 : Nat := baseWord 7 189
theorem init7_189 : initialOK (boxAt 7 189) (cachedGrid 7 189) base7_189 = true ∧
    basicTree 7 189 base7_189 = true := by
  have h : (initialOK (boxAt 7 189) (cachedGrid 7 189) base7_189 &&
      basicTree 7 189 base7_189) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_189 : Prepared 7 189 := Or.inr ⟨base7_189,init7_189⟩
def base7_190 : Nat := baseWord 7 190
theorem init7_190 : initialOK (boxAt 7 190) (cachedGrid 7 190) base7_190 = true ∧
    basicTree 7 190 base7_190 = true := by
  have h : (initialOK (boxAt 7 190) (cachedGrid 7 190) base7_190 &&
      basicTree 7 190 base7_190) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_190 : Prepared 7 190 := Or.inr ⟨base7_190,init7_190⟩
def base7_191 : Nat := baseWord 7 191
theorem init7_191 : initialOK (boxAt 7 191) (cachedGrid 7 191) base7_191 = true ∧
    basicTree 7 191 base7_191 = true := by
  have h : (initialOK (boxAt 7 191) (cachedGrid 7 191) base7_191 &&
      basicTree 7 191 base7_191) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_191 : Prepared 7 191 := Or.inr ⟨base7_191,init7_191⟩

end Stage8Universal.D512
