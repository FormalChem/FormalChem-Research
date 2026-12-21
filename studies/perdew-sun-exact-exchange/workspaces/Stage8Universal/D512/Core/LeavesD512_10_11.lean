import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_176 : Nat := baseWord 10 176
theorem init10_176 : initialOK (boxAt 10 176) (cachedGrid 10 176) base10_176 = true ∧
    basicTree 10 176 base10_176 = true := by
  have h : (initialOK (boxAt 10 176) (cachedGrid 10 176) base10_176 &&
      basicTree 10 176 base10_176) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_176 : Prepared 10 176 := Or.inr ⟨base10_176,init10_176⟩
def base10_177 : Nat := baseWord 10 177
theorem init10_177 : initialOK (boxAt 10 177) (cachedGrid 10 177) base10_177 = true ∧
    basicTree 10 177 base10_177 = true := by
  have h : (initialOK (boxAt 10 177) (cachedGrid 10 177) base10_177 &&
      basicTree 10 177 base10_177) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_177 : Prepared 10 177 := Or.inr ⟨base10_177,init10_177⟩
def base10_178 : Nat := baseWord 10 178
theorem init10_178 : initialOK (boxAt 10 178) (cachedGrid 10 178) base10_178 = true ∧
    basicTree 10 178 base10_178 = true := by
  have h : (initialOK (boxAt 10 178) (cachedGrid 10 178) base10_178 &&
      basicTree 10 178 base10_178) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_178 : Prepared 10 178 := Or.inr ⟨base10_178,init10_178⟩
def base10_179 : Nat := baseWord 10 179
theorem init10_179 : initialOK (boxAt 10 179) (cachedGrid 10 179) base10_179 = true ∧
    basicTree 10 179 base10_179 = true := by
  have h : (initialOK (boxAt 10 179) (cachedGrid 10 179) base10_179 &&
      basicTree 10 179 base10_179) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_179 : Prepared 10 179 := Or.inr ⟨base10_179,init10_179⟩
def base10_180 : Nat := baseWord 10 180
theorem init10_180 : initialOK (boxAt 10 180) (cachedGrid 10 180) base10_180 = true ∧
    basicTree 10 180 base10_180 = true := by
  have h : (initialOK (boxAt 10 180) (cachedGrid 10 180) base10_180 &&
      basicTree 10 180 base10_180) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_180 : Prepared 10 180 := Or.inr ⟨base10_180,init10_180⟩
def base10_181 : Nat := baseWord 10 181
theorem init10_181 : initialOK (boxAt 10 181) (cachedGrid 10 181) base10_181 = true ∧
    basicTree 10 181 base10_181 = true := by
  have h : (initialOK (boxAt 10 181) (cachedGrid 10 181) base10_181 &&
      basicTree 10 181 base10_181) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_181 : Prepared 10 181 := Or.inr ⟨base10_181,init10_181⟩
def base10_182 : Nat := baseWord 10 182
theorem init10_182 : initialOK (boxAt 10 182) (cachedGrid 10 182) base10_182 = true ∧
    basicTree 10 182 base10_182 = true := by
  have h : (initialOK (boxAt 10 182) (cachedGrid 10 182) base10_182 &&
      basicTree 10 182 base10_182) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_182 : Prepared 10 182 := Or.inr ⟨base10_182,init10_182⟩
def base10_183 : Nat := baseWord 10 183
theorem init10_183 : initialOK (boxAt 10 183) (cachedGrid 10 183) base10_183 = true ∧
    basicTree 10 183 base10_183 = true := by
  have h : (initialOK (boxAt 10 183) (cachedGrid 10 183) base10_183 &&
      basicTree 10 183 base10_183) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_183 : Prepared 10 183 := Or.inr ⟨base10_183,init10_183⟩
def base10_184 : Nat := baseWord 10 184
theorem init10_184 : initialOK (boxAt 10 184) (cachedGrid 10 184) base10_184 = true ∧
    basicTree 10 184 base10_184 = true := by
  have h : (initialOK (boxAt 10 184) (cachedGrid 10 184) base10_184 &&
      basicTree 10 184 base10_184) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_184 : Prepared 10 184 := Or.inr ⟨base10_184,init10_184⟩
def base10_185 : Nat := baseWord 10 185
theorem init10_185 : initialOK (boxAt 10 185) (cachedGrid 10 185) base10_185 = true ∧
    basicTree 10 185 base10_185 = true := by
  have h : (initialOK (boxAt 10 185) (cachedGrid 10 185) base10_185 &&
      basicTree 10 185 base10_185) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_185 : Prepared 10 185 := Or.inr ⟨base10_185,init10_185⟩
def base10_186 : Nat := baseWord 10 186
theorem init10_186 : initialOK (boxAt 10 186) (cachedGrid 10 186) base10_186 = true ∧
    basicTree 10 186 base10_186 = true := by
  have h : (initialOK (boxAt 10 186) (cachedGrid 10 186) base10_186 &&
      basicTree 10 186 base10_186) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_186 : Prepared 10 186 := Or.inr ⟨base10_186,init10_186⟩
def base10_187 : Nat := baseWord 10 187
theorem init10_187 : initialOK (boxAt 10 187) (cachedGrid 10 187) base10_187 = true ∧
    basicTree 10 187 base10_187 = true := by
  have h : (initialOK (boxAt 10 187) (cachedGrid 10 187) base10_187 &&
      basicTree 10 187 base10_187) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_187 : Prepared 10 187 := Or.inr ⟨base10_187,init10_187⟩
def base10_188 : Nat := baseWord 10 188
theorem init10_188 : initialOK (boxAt 10 188) (cachedGrid 10 188) base10_188 = true ∧
    basicTree 10 188 base10_188 = true := by
  have h : (initialOK (boxAt 10 188) (cachedGrid 10 188) base10_188 &&
      basicTree 10 188 base10_188) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_188 : Prepared 10 188 := Or.inr ⟨base10_188,init10_188⟩
def base10_189 : Nat := baseWord 10 189
theorem init10_189 : initialOK (boxAt 10 189) (cachedGrid 10 189) base10_189 = true ∧
    basicTree 10 189 base10_189 = true := by
  have h : (initialOK (boxAt 10 189) (cachedGrid 10 189) base10_189 &&
      basicTree 10 189 base10_189) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_189 : Prepared 10 189 := Or.inr ⟨base10_189,init10_189⟩
def base10_190 : Nat := baseWord 10 190
theorem init10_190 : initialOK (boxAt 10 190) (cachedGrid 10 190) base10_190 = true ∧
    basicTree 10 190 base10_190 = true := by
  have h : (initialOK (boxAt 10 190) (cachedGrid 10 190) base10_190 &&
      basicTree 10 190 base10_190) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_190 : Prepared 10 190 := Or.inr ⟨base10_190,init10_190⟩
def base10_191 : Nat := baseWord 10 191
theorem init10_191 : initialOK (boxAt 10 191) (cachedGrid 10 191) base10_191 = true ∧
    basicTree 10 191 base10_191 = true := by
  have h : (initialOK (boxAt 10 191) (cachedGrid 10 191) base10_191 &&
      basicTree 10 191 base10_191) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_191 : Prepared 10 191 := Or.inr ⟨base10_191,init10_191⟩

end Stage8Universal.D512
