import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base28_176 : Nat := baseWord 28 176
theorem init28_176 : initialOK (boxAt 28 176) (cachedGrid 28 176) base28_176 = true ∧
    basicTree 28 176 base28_176 = true := by
  have h : (initialOK (boxAt 28 176) (cachedGrid 28 176) base28_176 &&
      basicTree 28 176 base28_176) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_176 : Prepared 28 176 := Or.inr ⟨base28_176,init28_176⟩
def base28_177 : Nat := baseWord 28 177
theorem init28_177 : initialOK (boxAt 28 177) (cachedGrid 28 177) base28_177 = true ∧
    basicTree 28 177 base28_177 = true := by
  have h : (initialOK (boxAt 28 177) (cachedGrid 28 177) base28_177 &&
      basicTree 28 177 base28_177) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_177 : Prepared 28 177 := Or.inr ⟨base28_177,init28_177⟩
def base28_178 : Nat := baseWord 28 178
theorem init28_178 : initialOK (boxAt 28 178) (cachedGrid 28 178) base28_178 = true ∧
    basicTree 28 178 base28_178 = true := by
  have h : (initialOK (boxAt 28 178) (cachedGrid 28 178) base28_178 &&
      basicTree 28 178 base28_178) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_178 : Prepared 28 178 := Or.inr ⟨base28_178,init28_178⟩
def base28_179 : Nat := baseWord 28 179
theorem init28_179 : initialOK (boxAt 28 179) (cachedGrid 28 179) base28_179 = true ∧
    basicTree 28 179 base28_179 = true := by
  have h : (initialOK (boxAt 28 179) (cachedGrid 28 179) base28_179 &&
      basicTree 28 179 base28_179) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_179 : Prepared 28 179 := Or.inr ⟨base28_179,init28_179⟩
def base28_180 : Nat := baseWord 28 180
theorem init28_180 : initialOK (boxAt 28 180) (cachedGrid 28 180) base28_180 = true ∧
    basicTree 28 180 base28_180 = true := by
  have h : (initialOK (boxAt 28 180) (cachedGrid 28 180) base28_180 &&
      basicTree 28 180 base28_180) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_180 : Prepared 28 180 := Or.inr ⟨base28_180,init28_180⟩
def base28_181 : Nat := baseWord 28 181
theorem init28_181 : initialOK (boxAt 28 181) (cachedGrid 28 181) base28_181 = true ∧
    basicTree 28 181 base28_181 = true := by
  have h : (initialOK (boxAt 28 181) (cachedGrid 28 181) base28_181 &&
      basicTree 28 181 base28_181) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_181 : Prepared 28 181 := Or.inr ⟨base28_181,init28_181⟩
def base28_182 : Nat := baseWord 28 182
theorem init28_182 : initialOK (boxAt 28 182) (cachedGrid 28 182) base28_182 = true ∧
    basicTree 28 182 base28_182 = true := by
  have h : (initialOK (boxAt 28 182) (cachedGrid 28 182) base28_182 &&
      basicTree 28 182 base28_182) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_182 : Prepared 28 182 := Or.inr ⟨base28_182,init28_182⟩
def base28_183 : Nat := baseWord 28 183
theorem init28_183 : initialOK (boxAt 28 183) (cachedGrid 28 183) base28_183 = true ∧
    basicTree 28 183 base28_183 = true := by
  have h : (initialOK (boxAt 28 183) (cachedGrid 28 183) base28_183 &&
      basicTree 28 183 base28_183) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_183 : Prepared 28 183 := Or.inr ⟨base28_183,init28_183⟩
def base28_184 : Nat := baseWord 28 184
theorem init28_184 : initialOK (boxAt 28 184) (cachedGrid 28 184) base28_184 = true ∧
    basicTree 28 184 base28_184 = true := by
  have h : (initialOK (boxAt 28 184) (cachedGrid 28 184) base28_184 &&
      basicTree 28 184 base28_184) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_184 : Prepared 28 184 := Or.inr ⟨base28_184,init28_184⟩
def base28_185 : Nat := baseWord 28 185
theorem init28_185 : initialOK (boxAt 28 185) (cachedGrid 28 185) base28_185 = true ∧
    basicTree 28 185 base28_185 = true := by
  have h : (initialOK (boxAt 28 185) (cachedGrid 28 185) base28_185 &&
      basicTree 28 185 base28_185) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_185 : Prepared 28 185 := Or.inr ⟨base28_185,init28_185⟩
def base28_186 : Nat := baseWord 28 186
theorem init28_186 : initialOK (boxAt 28 186) (cachedGrid 28 186) base28_186 = true ∧
    basicTree 28 186 base28_186 = true := by
  have h : (initialOK (boxAt 28 186) (cachedGrid 28 186) base28_186 &&
      basicTree 28 186 base28_186) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_186 : Prepared 28 186 := Or.inr ⟨base28_186,init28_186⟩
def base28_187 : Nat := baseWord 28 187
theorem init28_187 : initialOK (boxAt 28 187) (cachedGrid 28 187) base28_187 = true ∧
    basicTree 28 187 base28_187 = true := by
  have h : (initialOK (boxAt 28 187) (cachedGrid 28 187) base28_187 &&
      basicTree 28 187 base28_187) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_187 : Prepared 28 187 := Or.inr ⟨base28_187,init28_187⟩
def base28_188 : Nat := baseWord 28 188
theorem init28_188 : initialOK (boxAt 28 188) (cachedGrid 28 188) base28_188 = true ∧
    basicTree 28 188 base28_188 = true := by
  have h : (initialOK (boxAt 28 188) (cachedGrid 28 188) base28_188 &&
      basicTree 28 188 base28_188) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_188 : Prepared 28 188 := Or.inr ⟨base28_188,init28_188⟩
def base28_189 : Nat := baseWord 28 189
theorem init28_189 : initialOK (boxAt 28 189) (cachedGrid 28 189) base28_189 = true ∧
    basicTree 28 189 base28_189 = true := by
  have h : (initialOK (boxAt 28 189) (cachedGrid 28 189) base28_189 &&
      basicTree 28 189 base28_189) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_189 : Prepared 28 189 := Or.inr ⟨base28_189,init28_189⟩
def base28_190 : Nat := baseWord 28 190
theorem init28_190 : initialOK (boxAt 28 190) (cachedGrid 28 190) base28_190 = true ∧
    basicTree 28 190 base28_190 = true := by
  have h : (initialOK (boxAt 28 190) (cachedGrid 28 190) base28_190 &&
      basicTree 28 190 base28_190) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_190 : Prepared 28 190 := Or.inr ⟨base28_190,init28_190⟩
def base28_191 : Nat := baseWord 28 191
theorem init28_191 : initialOK (boxAt 28 191) (cachedGrid 28 191) base28_191 = true ∧
    basicTree 28 191 base28_191 = true := by
  have h : (initialOK (boxAt 28 191) (cachedGrid 28 191) base28_191 &&
      basicTree 28 191 base28_191) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_191 : Prepared 28 191 := Or.inr ⟨base28_191,init28_191⟩

end Stage8Universal.D512
