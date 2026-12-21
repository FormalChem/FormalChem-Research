import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_176 : Nat := baseWord 3 176
theorem init3_176 : initialOK (boxAt 3 176) (cachedGrid 3 176) base3_176 = true ∧
    basicTree 3 176 base3_176 = true := by
  have h : (initialOK (boxAt 3 176) (cachedGrid 3 176) base3_176 &&
      basicTree 3 176 base3_176) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_176 : Prepared 3 176 := Or.inr ⟨base3_176,init3_176⟩
def base3_177 : Nat := baseWord 3 177
theorem init3_177 : initialOK (boxAt 3 177) (cachedGrid 3 177) base3_177 = true ∧
    basicTree 3 177 base3_177 = true := by
  have h : (initialOK (boxAt 3 177) (cachedGrid 3 177) base3_177 &&
      basicTree 3 177 base3_177) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_177 : Prepared 3 177 := Or.inr ⟨base3_177,init3_177⟩
def base3_178 : Nat := baseWord 3 178
theorem init3_178 : initialOK (boxAt 3 178) (cachedGrid 3 178) base3_178 = true ∧
    basicTree 3 178 base3_178 = true := by
  have h : (initialOK (boxAt 3 178) (cachedGrid 3 178) base3_178 &&
      basicTree 3 178 base3_178) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_178 : Prepared 3 178 := Or.inr ⟨base3_178,init3_178⟩
def base3_179 : Nat := baseWord 3 179
theorem init3_179 : initialOK (boxAt 3 179) (cachedGrid 3 179) base3_179 = true ∧
    basicTree 3 179 base3_179 = true := by
  have h : (initialOK (boxAt 3 179) (cachedGrid 3 179) base3_179 &&
      basicTree 3 179 base3_179) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_179 : Prepared 3 179 := Or.inr ⟨base3_179,init3_179⟩
def base3_180 : Nat := baseWord 3 180
theorem init3_180 : initialOK (boxAt 3 180) (cachedGrid 3 180) base3_180 = true ∧
    basicTree 3 180 base3_180 = true := by
  have h : (initialOK (boxAt 3 180) (cachedGrid 3 180) base3_180 &&
      basicTree 3 180 base3_180) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_180 : Prepared 3 180 := Or.inr ⟨base3_180,init3_180⟩
def base3_181 : Nat := baseWord 3 181
theorem init3_181 : initialOK (boxAt 3 181) (cachedGrid 3 181) base3_181 = true ∧
    basicTree 3 181 base3_181 = true := by
  have h : (initialOK (boxAt 3 181) (cachedGrid 3 181) base3_181 &&
      basicTree 3 181 base3_181) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_181 : Prepared 3 181 := Or.inr ⟨base3_181,init3_181⟩
def base3_182 : Nat := baseWord 3 182
theorem init3_182 : initialOK (boxAt 3 182) (cachedGrid 3 182) base3_182 = true ∧
    basicTree 3 182 base3_182 = true := by
  have h : (initialOK (boxAt 3 182) (cachedGrid 3 182) base3_182 &&
      basicTree 3 182 base3_182) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_182 : Prepared 3 182 := Or.inr ⟨base3_182,init3_182⟩
def base3_183 : Nat := baseWord 3 183
theorem init3_183 : initialOK (boxAt 3 183) (cachedGrid 3 183) base3_183 = true ∧
    basicTree 3 183 base3_183 = true := by
  have h : (initialOK (boxAt 3 183) (cachedGrid 3 183) base3_183 &&
      basicTree 3 183 base3_183) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_183 : Prepared 3 183 := Or.inr ⟨base3_183,init3_183⟩
def base3_184 : Nat := baseWord 3 184
theorem init3_184 : initialOK (boxAt 3 184) (cachedGrid 3 184) base3_184 = true ∧
    basicTree 3 184 base3_184 = true := by
  have h : (initialOK (boxAt 3 184) (cachedGrid 3 184) base3_184 &&
      basicTree 3 184 base3_184) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_184 : Prepared 3 184 := Or.inr ⟨base3_184,init3_184⟩
def base3_185 : Nat := baseWord 3 185
theorem init3_185 : initialOK (boxAt 3 185) (cachedGrid 3 185) base3_185 = true ∧
    basicTree 3 185 base3_185 = true := by
  have h : (initialOK (boxAt 3 185) (cachedGrid 3 185) base3_185 &&
      basicTree 3 185 base3_185) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_185 : Prepared 3 185 := Or.inr ⟨base3_185,init3_185⟩
def base3_186 : Nat := baseWord 3 186
theorem init3_186 : initialOK (boxAt 3 186) (cachedGrid 3 186) base3_186 = true ∧
    basicTree 3 186 base3_186 = true := by
  have h : (initialOK (boxAt 3 186) (cachedGrid 3 186) base3_186 &&
      basicTree 3 186 base3_186) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_186 : Prepared 3 186 := Or.inr ⟨base3_186,init3_186⟩
def base3_187 : Nat := baseWord 3 187
theorem init3_187 : initialOK (boxAt 3 187) (cachedGrid 3 187) base3_187 = true ∧
    basicTree 3 187 base3_187 = true := by
  have h : (initialOK (boxAt 3 187) (cachedGrid 3 187) base3_187 &&
      basicTree 3 187 base3_187) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_187 : Prepared 3 187 := Or.inr ⟨base3_187,init3_187⟩
def base3_188 : Nat := baseWord 3 188
theorem init3_188 : initialOK (boxAt 3 188) (cachedGrid 3 188) base3_188 = true ∧
    basicTree 3 188 base3_188 = true := by
  have h : (initialOK (boxAt 3 188) (cachedGrid 3 188) base3_188 &&
      basicTree 3 188 base3_188) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_188 : Prepared 3 188 := Or.inr ⟨base3_188,init3_188⟩
def base3_189 : Nat := baseWord 3 189
theorem init3_189 : initialOK (boxAt 3 189) (cachedGrid 3 189) base3_189 = true ∧
    basicTree 3 189 base3_189 = true := by
  have h : (initialOK (boxAt 3 189) (cachedGrid 3 189) base3_189 &&
      basicTree 3 189 base3_189) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_189 : Prepared 3 189 := Or.inr ⟨base3_189,init3_189⟩
def base3_190 : Nat := baseWord 3 190
theorem init3_190 : initialOK (boxAt 3 190) (cachedGrid 3 190) base3_190 = true ∧
    basicTree 3 190 base3_190 = true := by
  have h : (initialOK (boxAt 3 190) (cachedGrid 3 190) base3_190 &&
      basicTree 3 190 base3_190) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_190 : Prepared 3 190 := Or.inr ⟨base3_190,init3_190⟩
def base3_191 : Nat := baseWord 3 191
theorem init3_191 : initialOK (boxAt 3 191) (cachedGrid 3 191) base3_191 = true ∧
    basicTree 3 191 base3_191 = true := by
  have h : (initialOK (boxAt 3 191) (cachedGrid 3 191) base3_191 &&
      basicTree 3 191 base3_191) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_191 : Prepared 3 191 := Or.inr ⟨base3_191,init3_191⟩

end Stage8Universal.D512
