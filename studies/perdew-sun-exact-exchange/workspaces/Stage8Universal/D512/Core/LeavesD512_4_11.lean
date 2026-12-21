import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_176 : Nat := baseWord 4 176
theorem init4_176 : initialOK (boxAt 4 176) (cachedGrid 4 176) base4_176 = true ∧
    basicTree 4 176 base4_176 = true := by
  have h : (initialOK (boxAt 4 176) (cachedGrid 4 176) base4_176 &&
      basicTree 4 176 base4_176) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_176 : Prepared 4 176 := Or.inr ⟨base4_176,init4_176⟩
def base4_177 : Nat := baseWord 4 177
theorem init4_177 : initialOK (boxAt 4 177) (cachedGrid 4 177) base4_177 = true ∧
    basicTree 4 177 base4_177 = true := by
  have h : (initialOK (boxAt 4 177) (cachedGrid 4 177) base4_177 &&
      basicTree 4 177 base4_177) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_177 : Prepared 4 177 := Or.inr ⟨base4_177,init4_177⟩
def base4_178 : Nat := baseWord 4 178
theorem init4_178 : initialOK (boxAt 4 178) (cachedGrid 4 178) base4_178 = true ∧
    basicTree 4 178 base4_178 = true := by
  have h : (initialOK (boxAt 4 178) (cachedGrid 4 178) base4_178 &&
      basicTree 4 178 base4_178) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_178 : Prepared 4 178 := Or.inr ⟨base4_178,init4_178⟩
def base4_179 : Nat := baseWord 4 179
theorem init4_179 : initialOK (boxAt 4 179) (cachedGrid 4 179) base4_179 = true ∧
    basicTree 4 179 base4_179 = true := by
  have h : (initialOK (boxAt 4 179) (cachedGrid 4 179) base4_179 &&
      basicTree 4 179 base4_179) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_179 : Prepared 4 179 := Or.inr ⟨base4_179,init4_179⟩
def base4_180 : Nat := baseWord 4 180
theorem init4_180 : initialOK (boxAt 4 180) (cachedGrid 4 180) base4_180 = true ∧
    basicTree 4 180 base4_180 = true := by
  have h : (initialOK (boxAt 4 180) (cachedGrid 4 180) base4_180 &&
      basicTree 4 180 base4_180) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_180 : Prepared 4 180 := Or.inr ⟨base4_180,init4_180⟩
def base4_181 : Nat := baseWord 4 181
theorem init4_181 : initialOK (boxAt 4 181) (cachedGrid 4 181) base4_181 = true ∧
    basicTree 4 181 base4_181 = true := by
  have h : (initialOK (boxAt 4 181) (cachedGrid 4 181) base4_181 &&
      basicTree 4 181 base4_181) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_181 : Prepared 4 181 := Or.inr ⟨base4_181,init4_181⟩
def base4_182 : Nat := baseWord 4 182
theorem init4_182 : initialOK (boxAt 4 182) (cachedGrid 4 182) base4_182 = true ∧
    basicTree 4 182 base4_182 = true := by
  have h : (initialOK (boxAt 4 182) (cachedGrid 4 182) base4_182 &&
      basicTree 4 182 base4_182) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_182 : Prepared 4 182 := Or.inr ⟨base4_182,init4_182⟩
def base4_183 : Nat := baseWord 4 183
theorem init4_183 : initialOK (boxAt 4 183) (cachedGrid 4 183) base4_183 = true ∧
    basicTree 4 183 base4_183 = true := by
  have h : (initialOK (boxAt 4 183) (cachedGrid 4 183) base4_183 &&
      basicTree 4 183 base4_183) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_183 : Prepared 4 183 := Or.inr ⟨base4_183,init4_183⟩
def base4_184 : Nat := baseWord 4 184
theorem init4_184 : initialOK (boxAt 4 184) (cachedGrid 4 184) base4_184 = true ∧
    basicTree 4 184 base4_184 = true := by
  have h : (initialOK (boxAt 4 184) (cachedGrid 4 184) base4_184 &&
      basicTree 4 184 base4_184) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_184 : Prepared 4 184 := Or.inr ⟨base4_184,init4_184⟩
def base4_185 : Nat := baseWord 4 185
theorem init4_185 : initialOK (boxAt 4 185) (cachedGrid 4 185) base4_185 = true ∧
    basicTree 4 185 base4_185 = true := by
  have h : (initialOK (boxAt 4 185) (cachedGrid 4 185) base4_185 &&
      basicTree 4 185 base4_185) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_185 : Prepared 4 185 := Or.inr ⟨base4_185,init4_185⟩
def base4_186 : Nat := baseWord 4 186
theorem init4_186 : initialOK (boxAt 4 186) (cachedGrid 4 186) base4_186 = true ∧
    basicTree 4 186 base4_186 = true := by
  have h : (initialOK (boxAt 4 186) (cachedGrid 4 186) base4_186 &&
      basicTree 4 186 base4_186) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_186 : Prepared 4 186 := Or.inr ⟨base4_186,init4_186⟩
def base4_187 : Nat := baseWord 4 187
theorem init4_187 : initialOK (boxAt 4 187) (cachedGrid 4 187) base4_187 = true ∧
    basicTree 4 187 base4_187 = true := by
  have h : (initialOK (boxAt 4 187) (cachedGrid 4 187) base4_187 &&
      basicTree 4 187 base4_187) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_187 : Prepared 4 187 := Or.inr ⟨base4_187,init4_187⟩
def base4_188 : Nat := baseWord 4 188
theorem init4_188 : initialOK (boxAt 4 188) (cachedGrid 4 188) base4_188 = true ∧
    basicTree 4 188 base4_188 = true := by
  have h : (initialOK (boxAt 4 188) (cachedGrid 4 188) base4_188 &&
      basicTree 4 188 base4_188) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_188 : Prepared 4 188 := Or.inr ⟨base4_188,init4_188⟩
def base4_189 : Nat := baseWord 4 189
theorem init4_189 : initialOK (boxAt 4 189) (cachedGrid 4 189) base4_189 = true ∧
    basicTree 4 189 base4_189 = true := by
  have h : (initialOK (boxAt 4 189) (cachedGrid 4 189) base4_189 &&
      basicTree 4 189 base4_189) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_189 : Prepared 4 189 := Or.inr ⟨base4_189,init4_189⟩
def base4_190 : Nat := baseWord 4 190
theorem init4_190 : initialOK (boxAt 4 190) (cachedGrid 4 190) base4_190 = true ∧
    basicTree 4 190 base4_190 = true := by
  have h : (initialOK (boxAt 4 190) (cachedGrid 4 190) base4_190 &&
      basicTree 4 190 base4_190) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_190 : Prepared 4 190 := Or.inr ⟨base4_190,init4_190⟩
def base4_191 : Nat := baseWord 4 191
theorem init4_191 : initialOK (boxAt 4 191) (cachedGrid 4 191) base4_191 = true ∧
    basicTree 4 191 base4_191 = true := by
  have h : (initialOK (boxAt 4 191) (cachedGrid 4 191) base4_191 &&
      basicTree 4 191 base4_191) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_191 : Prepared 4 191 := Or.inr ⟨base4_191,init4_191⟩

end Stage8Universal.D512
