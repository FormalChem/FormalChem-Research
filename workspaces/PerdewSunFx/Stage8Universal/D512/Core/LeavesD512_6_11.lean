import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_176 : Nat := baseWord 6 176
theorem init6_176 : initialOK (boxAt 6 176) (cachedGrid 6 176) base6_176 = true ∧
    basicTree 6 176 base6_176 = true := by
  have h : (initialOK (boxAt 6 176) (cachedGrid 6 176) base6_176 &&
      basicTree 6 176 base6_176) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_176 : Prepared 6 176 := Or.inr ⟨base6_176,init6_176⟩
def base6_177 : Nat := baseWord 6 177
theorem init6_177 : initialOK (boxAt 6 177) (cachedGrid 6 177) base6_177 = true ∧
    basicTree 6 177 base6_177 = true := by
  have h : (initialOK (boxAt 6 177) (cachedGrid 6 177) base6_177 &&
      basicTree 6 177 base6_177) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_177 : Prepared 6 177 := Or.inr ⟨base6_177,init6_177⟩
def base6_178 : Nat := baseWord 6 178
theorem init6_178 : initialOK (boxAt 6 178) (cachedGrid 6 178) base6_178 = true ∧
    basicTree 6 178 base6_178 = true := by
  have h : (initialOK (boxAt 6 178) (cachedGrid 6 178) base6_178 &&
      basicTree 6 178 base6_178) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_178 : Prepared 6 178 := Or.inr ⟨base6_178,init6_178⟩
def base6_179 : Nat := baseWord 6 179
theorem init6_179 : initialOK (boxAt 6 179) (cachedGrid 6 179) base6_179 = true ∧
    basicTree 6 179 base6_179 = true := by
  have h : (initialOK (boxAt 6 179) (cachedGrid 6 179) base6_179 &&
      basicTree 6 179 base6_179) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_179 : Prepared 6 179 := Or.inr ⟨base6_179,init6_179⟩
def base6_180 : Nat := baseWord 6 180
theorem init6_180 : initialOK (boxAt 6 180) (cachedGrid 6 180) base6_180 = true ∧
    basicTree 6 180 base6_180 = true := by
  have h : (initialOK (boxAt 6 180) (cachedGrid 6 180) base6_180 &&
      basicTree 6 180 base6_180) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_180 : Prepared 6 180 := Or.inr ⟨base6_180,init6_180⟩
def base6_181 : Nat := baseWord 6 181
theorem init6_181 : initialOK (boxAt 6 181) (cachedGrid 6 181) base6_181 = true ∧
    basicTree 6 181 base6_181 = true := by
  have h : (initialOK (boxAt 6 181) (cachedGrid 6 181) base6_181 &&
      basicTree 6 181 base6_181) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_181 : Prepared 6 181 := Or.inr ⟨base6_181,init6_181⟩
def base6_182 : Nat := baseWord 6 182
theorem init6_182 : initialOK (boxAt 6 182) (cachedGrid 6 182) base6_182 = true ∧
    basicTree 6 182 base6_182 = true := by
  have h : (initialOK (boxAt 6 182) (cachedGrid 6 182) base6_182 &&
      basicTree 6 182 base6_182) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_182 : Prepared 6 182 := Or.inr ⟨base6_182,init6_182⟩
def base6_183 : Nat := baseWord 6 183
theorem init6_183 : initialOK (boxAt 6 183) (cachedGrid 6 183) base6_183 = true ∧
    basicTree 6 183 base6_183 = true := by
  have h : (initialOK (boxAt 6 183) (cachedGrid 6 183) base6_183 &&
      basicTree 6 183 base6_183) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_183 : Prepared 6 183 := Or.inr ⟨base6_183,init6_183⟩
def base6_184 : Nat := baseWord 6 184
theorem init6_184 : initialOK (boxAt 6 184) (cachedGrid 6 184) base6_184 = true ∧
    basicTree 6 184 base6_184 = true := by
  have h : (initialOK (boxAt 6 184) (cachedGrid 6 184) base6_184 &&
      basicTree 6 184 base6_184) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_184 : Prepared 6 184 := Or.inr ⟨base6_184,init6_184⟩
def base6_185 : Nat := baseWord 6 185
theorem init6_185 : initialOK (boxAt 6 185) (cachedGrid 6 185) base6_185 = true ∧
    basicTree 6 185 base6_185 = true := by
  have h : (initialOK (boxAt 6 185) (cachedGrid 6 185) base6_185 &&
      basicTree 6 185 base6_185) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_185 : Prepared 6 185 := Or.inr ⟨base6_185,init6_185⟩
def base6_186 : Nat := baseWord 6 186
theorem init6_186 : initialOK (boxAt 6 186) (cachedGrid 6 186) base6_186 = true ∧
    basicTree 6 186 base6_186 = true := by
  have h : (initialOK (boxAt 6 186) (cachedGrid 6 186) base6_186 &&
      basicTree 6 186 base6_186) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_186 : Prepared 6 186 := Or.inr ⟨base6_186,init6_186⟩
def base6_187 : Nat := baseWord 6 187
theorem init6_187 : initialOK (boxAt 6 187) (cachedGrid 6 187) base6_187 = true ∧
    basicTree 6 187 base6_187 = true := by
  have h : (initialOK (boxAt 6 187) (cachedGrid 6 187) base6_187 &&
      basicTree 6 187 base6_187) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_187 : Prepared 6 187 := Or.inr ⟨base6_187,init6_187⟩
def base6_188 : Nat := baseWord 6 188
theorem init6_188 : initialOK (boxAt 6 188) (cachedGrid 6 188) base6_188 = true ∧
    basicTree 6 188 base6_188 = true := by
  have h : (initialOK (boxAt 6 188) (cachedGrid 6 188) base6_188 &&
      basicTree 6 188 base6_188) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_188 : Prepared 6 188 := Or.inr ⟨base6_188,init6_188⟩
def base6_189 : Nat := baseWord 6 189
theorem init6_189 : initialOK (boxAt 6 189) (cachedGrid 6 189) base6_189 = true ∧
    basicTree 6 189 base6_189 = true := by
  have h : (initialOK (boxAt 6 189) (cachedGrid 6 189) base6_189 &&
      basicTree 6 189 base6_189) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_189 : Prepared 6 189 := Or.inr ⟨base6_189,init6_189⟩
def base6_190 : Nat := baseWord 6 190
theorem init6_190 : initialOK (boxAt 6 190) (cachedGrid 6 190) base6_190 = true ∧
    basicTree 6 190 base6_190 = true := by
  have h : (initialOK (boxAt 6 190) (cachedGrid 6 190) base6_190 &&
      basicTree 6 190 base6_190) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_190 : Prepared 6 190 := Or.inr ⟨base6_190,init6_190⟩
def base6_191 : Nat := baseWord 6 191
theorem init6_191 : initialOK (boxAt 6 191) (cachedGrid 6 191) base6_191 = true ∧
    basicTree 6 191 base6_191 = true := by
  have h : (initialOK (boxAt 6 191) (cachedGrid 6 191) base6_191 &&
      basicTree 6 191 base6_191) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_191 : Prepared 6 191 := Or.inr ⟨base6_191,init6_191⟩

end Stage8Universal.D512
