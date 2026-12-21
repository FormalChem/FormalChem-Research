import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base12_176 : Nat := baseWord 12 176
theorem init12_176 : initialOK (boxAt 12 176) (cachedGrid 12 176) base12_176 = true ∧
    basicTree 12 176 base12_176 = true := by
  have h : (initialOK (boxAt 12 176) (cachedGrid 12 176) base12_176 &&
      basicTree 12 176 base12_176) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_176 : Prepared 12 176 := Or.inr ⟨base12_176,init12_176⟩
def base12_177 : Nat := baseWord 12 177
theorem init12_177 : initialOK (boxAt 12 177) (cachedGrid 12 177) base12_177 = true ∧
    basicTree 12 177 base12_177 = true := by
  have h : (initialOK (boxAt 12 177) (cachedGrid 12 177) base12_177 &&
      basicTree 12 177 base12_177) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_177 : Prepared 12 177 := Or.inr ⟨base12_177,init12_177⟩
def base12_178 : Nat := baseWord 12 178
theorem init12_178 : initialOK (boxAt 12 178) (cachedGrid 12 178) base12_178 = true ∧
    basicTree 12 178 base12_178 = true := by
  have h : (initialOK (boxAt 12 178) (cachedGrid 12 178) base12_178 &&
      basicTree 12 178 base12_178) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_178 : Prepared 12 178 := Or.inr ⟨base12_178,init12_178⟩
def base12_179 : Nat := baseWord 12 179
theorem init12_179 : initialOK (boxAt 12 179) (cachedGrid 12 179) base12_179 = true ∧
    basicTree 12 179 base12_179 = true := by
  have h : (initialOK (boxAt 12 179) (cachedGrid 12 179) base12_179 &&
      basicTree 12 179 base12_179) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_179 : Prepared 12 179 := Or.inr ⟨base12_179,init12_179⟩
def base12_180 : Nat := baseWord 12 180
theorem init12_180 : initialOK (boxAt 12 180) (cachedGrid 12 180) base12_180 = true ∧
    basicTree 12 180 base12_180 = true := by
  have h : (initialOK (boxAt 12 180) (cachedGrid 12 180) base12_180 &&
      basicTree 12 180 base12_180) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_180 : Prepared 12 180 := Or.inr ⟨base12_180,init12_180⟩
def base12_181 : Nat := baseWord 12 181
theorem init12_181 : initialOK (boxAt 12 181) (cachedGrid 12 181) base12_181 = true ∧
    basicTree 12 181 base12_181 = true := by
  have h : (initialOK (boxAt 12 181) (cachedGrid 12 181) base12_181 &&
      basicTree 12 181 base12_181) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_181 : Prepared 12 181 := Or.inr ⟨base12_181,init12_181⟩
def base12_182 : Nat := baseWord 12 182
theorem init12_182 : initialOK (boxAt 12 182) (cachedGrid 12 182) base12_182 = true ∧
    basicTree 12 182 base12_182 = true := by
  have h : (initialOK (boxAt 12 182) (cachedGrid 12 182) base12_182 &&
      basicTree 12 182 base12_182) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_182 : Prepared 12 182 := Or.inr ⟨base12_182,init12_182⟩
def base12_183 : Nat := baseWord 12 183
theorem init12_183 : initialOK (boxAt 12 183) (cachedGrid 12 183) base12_183 = true ∧
    basicTree 12 183 base12_183 = true := by
  have h : (initialOK (boxAt 12 183) (cachedGrid 12 183) base12_183 &&
      basicTree 12 183 base12_183) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_183 : Prepared 12 183 := Or.inr ⟨base12_183,init12_183⟩
def base12_184 : Nat := baseWord 12 184
theorem init12_184 : initialOK (boxAt 12 184) (cachedGrid 12 184) base12_184 = true ∧
    basicTree 12 184 base12_184 = true := by
  have h : (initialOK (boxAt 12 184) (cachedGrid 12 184) base12_184 &&
      basicTree 12 184 base12_184) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_184 : Prepared 12 184 := Or.inr ⟨base12_184,init12_184⟩
def base12_185 : Nat := baseWord 12 185
theorem init12_185 : initialOK (boxAt 12 185) (cachedGrid 12 185) base12_185 = true ∧
    basicTree 12 185 base12_185 = true := by
  have h : (initialOK (boxAt 12 185) (cachedGrid 12 185) base12_185 &&
      basicTree 12 185 base12_185) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_185 : Prepared 12 185 := Or.inr ⟨base12_185,init12_185⟩
def base12_186 : Nat := baseWord 12 186
theorem init12_186 : initialOK (boxAt 12 186) (cachedGrid 12 186) base12_186 = true ∧
    basicTree 12 186 base12_186 = true := by
  have h : (initialOK (boxAt 12 186) (cachedGrid 12 186) base12_186 &&
      basicTree 12 186 base12_186) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_186 : Prepared 12 186 := Or.inr ⟨base12_186,init12_186⟩
def base12_187 : Nat := baseWord 12 187
theorem init12_187 : initialOK (boxAt 12 187) (cachedGrid 12 187) base12_187 = true ∧
    basicTree 12 187 base12_187 = true := by
  have h : (initialOK (boxAt 12 187) (cachedGrid 12 187) base12_187 &&
      basicTree 12 187 base12_187) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_187 : Prepared 12 187 := Or.inr ⟨base12_187,init12_187⟩
def base12_188 : Nat := baseWord 12 188
theorem init12_188 : initialOK (boxAt 12 188) (cachedGrid 12 188) base12_188 = true ∧
    basicTree 12 188 base12_188 = true := by
  have h : (initialOK (boxAt 12 188) (cachedGrid 12 188) base12_188 &&
      basicTree 12 188 base12_188) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_188 : Prepared 12 188 := Or.inr ⟨base12_188,init12_188⟩
def base12_189 : Nat := baseWord 12 189
theorem init12_189 : initialOK (boxAt 12 189) (cachedGrid 12 189) base12_189 = true ∧
    basicTree 12 189 base12_189 = true := by
  have h : (initialOK (boxAt 12 189) (cachedGrid 12 189) base12_189 &&
      basicTree 12 189 base12_189) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_189 : Prepared 12 189 := Or.inr ⟨base12_189,init12_189⟩
def base12_190 : Nat := baseWord 12 190
theorem init12_190 : initialOK (boxAt 12 190) (cachedGrid 12 190) base12_190 = true ∧
    basicTree 12 190 base12_190 = true := by
  have h : (initialOK (boxAt 12 190) (cachedGrid 12 190) base12_190 &&
      basicTree 12 190 base12_190) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_190 : Prepared 12 190 := Or.inr ⟨base12_190,init12_190⟩
def base12_191 : Nat := baseWord 12 191
theorem init12_191 : initialOK (boxAt 12 191) (cachedGrid 12 191) base12_191 = true ∧
    basicTree 12 191 base12_191 = true := by
  have h : (initialOK (boxAt 12 191) (cachedGrid 12 191) base12_191 &&
      basicTree 12 191 base12_191) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_191 : Prepared 12 191 := Or.inr ⟨base12_191,init12_191⟩

end Stage8Universal.D512
