import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base14_176 : Nat := baseWord 14 176
theorem init14_176 : initialOK (boxAt 14 176) (cachedGrid 14 176) base14_176 = true ∧
    basicTree 14 176 base14_176 = true := by
  have h : (initialOK (boxAt 14 176) (cachedGrid 14 176) base14_176 &&
      basicTree 14 176 base14_176) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_176 : Prepared 14 176 := Or.inr ⟨base14_176,init14_176⟩
def base14_177 : Nat := baseWord 14 177
theorem init14_177 : initialOK (boxAt 14 177) (cachedGrid 14 177) base14_177 = true ∧
    basicTree 14 177 base14_177 = true := by
  have h : (initialOK (boxAt 14 177) (cachedGrid 14 177) base14_177 &&
      basicTree 14 177 base14_177) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_177 : Prepared 14 177 := Or.inr ⟨base14_177,init14_177⟩
def base14_178 : Nat := baseWord 14 178
theorem init14_178 : initialOK (boxAt 14 178) (cachedGrid 14 178) base14_178 = true ∧
    basicTree 14 178 base14_178 = true := by
  have h : (initialOK (boxAt 14 178) (cachedGrid 14 178) base14_178 &&
      basicTree 14 178 base14_178) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_178 : Prepared 14 178 := Or.inr ⟨base14_178,init14_178⟩
def base14_179 : Nat := baseWord 14 179
theorem init14_179 : initialOK (boxAt 14 179) (cachedGrid 14 179) base14_179 = true ∧
    basicTree 14 179 base14_179 = true := by
  have h : (initialOK (boxAt 14 179) (cachedGrid 14 179) base14_179 &&
      basicTree 14 179 base14_179) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_179 : Prepared 14 179 := Or.inr ⟨base14_179,init14_179⟩
def base14_180 : Nat := baseWord 14 180
theorem init14_180 : initialOK (boxAt 14 180) (cachedGrid 14 180) base14_180 = true ∧
    basicTree 14 180 base14_180 = true := by
  have h : (initialOK (boxAt 14 180) (cachedGrid 14 180) base14_180 &&
      basicTree 14 180 base14_180) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_180 : Prepared 14 180 := Or.inr ⟨base14_180,init14_180⟩
def base14_181 : Nat := baseWord 14 181
theorem init14_181 : initialOK (boxAt 14 181) (cachedGrid 14 181) base14_181 = true ∧
    basicTree 14 181 base14_181 = true := by
  have h : (initialOK (boxAt 14 181) (cachedGrid 14 181) base14_181 &&
      basicTree 14 181 base14_181) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_181 : Prepared 14 181 := Or.inr ⟨base14_181,init14_181⟩
def base14_182 : Nat := baseWord 14 182
theorem init14_182 : initialOK (boxAt 14 182) (cachedGrid 14 182) base14_182 = true ∧
    basicTree 14 182 base14_182 = true := by
  have h : (initialOK (boxAt 14 182) (cachedGrid 14 182) base14_182 &&
      basicTree 14 182 base14_182) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_182 : Prepared 14 182 := Or.inr ⟨base14_182,init14_182⟩
def base14_183 : Nat := baseWord 14 183
theorem init14_183 : initialOK (boxAt 14 183) (cachedGrid 14 183) base14_183 = true ∧
    basicTree 14 183 base14_183 = true := by
  have h : (initialOK (boxAt 14 183) (cachedGrid 14 183) base14_183 &&
      basicTree 14 183 base14_183) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_183 : Prepared 14 183 := Or.inr ⟨base14_183,init14_183⟩
def base14_184 : Nat := baseWord 14 184
theorem init14_184 : initialOK (boxAt 14 184) (cachedGrid 14 184) base14_184 = true ∧
    basicTree 14 184 base14_184 = true := by
  have h : (initialOK (boxAt 14 184) (cachedGrid 14 184) base14_184 &&
      basicTree 14 184 base14_184) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_184 : Prepared 14 184 := Or.inr ⟨base14_184,init14_184⟩
def base14_185 : Nat := baseWord 14 185
theorem init14_185 : initialOK (boxAt 14 185) (cachedGrid 14 185) base14_185 = true ∧
    basicTree 14 185 base14_185 = true := by
  have h : (initialOK (boxAt 14 185) (cachedGrid 14 185) base14_185 &&
      basicTree 14 185 base14_185) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_185 : Prepared 14 185 := Or.inr ⟨base14_185,init14_185⟩
def base14_186 : Nat := baseWord 14 186
theorem init14_186 : initialOK (boxAt 14 186) (cachedGrid 14 186) base14_186 = true ∧
    basicTree 14 186 base14_186 = true := by
  have h : (initialOK (boxAt 14 186) (cachedGrid 14 186) base14_186 &&
      basicTree 14 186 base14_186) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_186 : Prepared 14 186 := Or.inr ⟨base14_186,init14_186⟩
def base14_187 : Nat := baseWord 14 187
theorem init14_187 : initialOK (boxAt 14 187) (cachedGrid 14 187) base14_187 = true ∧
    basicTree 14 187 base14_187 = true := by
  have h : (initialOK (boxAt 14 187) (cachedGrid 14 187) base14_187 &&
      basicTree 14 187 base14_187) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_187 : Prepared 14 187 := Or.inr ⟨base14_187,init14_187⟩
def base14_188 : Nat := baseWord 14 188
theorem init14_188 : initialOK (boxAt 14 188) (cachedGrid 14 188) base14_188 = true ∧
    basicTree 14 188 base14_188 = true := by
  have h : (initialOK (boxAt 14 188) (cachedGrid 14 188) base14_188 &&
      basicTree 14 188 base14_188) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_188 : Prepared 14 188 := Or.inr ⟨base14_188,init14_188⟩
def base14_189 : Nat := baseWord 14 189
theorem init14_189 : initialOK (boxAt 14 189) (cachedGrid 14 189) base14_189 = true ∧
    basicTree 14 189 base14_189 = true := by
  have h : (initialOK (boxAt 14 189) (cachedGrid 14 189) base14_189 &&
      basicTree 14 189 base14_189) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_189 : Prepared 14 189 := Or.inr ⟨base14_189,init14_189⟩
def base14_190 : Nat := baseWord 14 190
theorem init14_190 : initialOK (boxAt 14 190) (cachedGrid 14 190) base14_190 = true ∧
    basicTree 14 190 base14_190 = true := by
  have h : (initialOK (boxAt 14 190) (cachedGrid 14 190) base14_190 &&
      basicTree 14 190 base14_190) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_190 : Prepared 14 190 := Or.inr ⟨base14_190,init14_190⟩
def base14_191 : Nat := baseWord 14 191
theorem init14_191 : initialOK (boxAt 14 191) (cachedGrid 14 191) base14_191 = true ∧
    basicTree 14 191 base14_191 = true := by
  have h : (initialOK (boxAt 14 191) (cachedGrid 14 191) base14_191 &&
      basicTree 14 191 base14_191) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_191 : Prepared 14 191 := Or.inr ⟨base14_191,init14_191⟩

end Stage8Universal.D512
