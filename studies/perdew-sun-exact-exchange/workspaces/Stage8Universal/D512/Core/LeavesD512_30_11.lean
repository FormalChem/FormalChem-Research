import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base30_176 : Nat := baseWord 30 176
theorem init30_176 : initialOK (boxAt 30 176) (cachedGrid 30 176) base30_176 = true ∧
    basicTree 30 176 base30_176 = true := by
  have h : (initialOK (boxAt 30 176) (cachedGrid 30 176) base30_176 &&
      basicTree 30 176 base30_176) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_176 : Prepared 30 176 := Or.inr ⟨base30_176,init30_176⟩
def base30_177 : Nat := baseWord 30 177
theorem init30_177 : initialOK (boxAt 30 177) (cachedGrid 30 177) base30_177 = true ∧
    basicTree 30 177 base30_177 = true := by
  have h : (initialOK (boxAt 30 177) (cachedGrid 30 177) base30_177 &&
      basicTree 30 177 base30_177) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_177 : Prepared 30 177 := Or.inr ⟨base30_177,init30_177⟩
def base30_178 : Nat := baseWord 30 178
theorem init30_178 : initialOK (boxAt 30 178) (cachedGrid 30 178) base30_178 = true ∧
    basicTree 30 178 base30_178 = true := by
  have h : (initialOK (boxAt 30 178) (cachedGrid 30 178) base30_178 &&
      basicTree 30 178 base30_178) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_178 : Prepared 30 178 := Or.inr ⟨base30_178,init30_178⟩
def base30_179 : Nat := baseWord 30 179
theorem init30_179 : initialOK (boxAt 30 179) (cachedGrid 30 179) base30_179 = true ∧
    basicTree 30 179 base30_179 = true := by
  have h : (initialOK (boxAt 30 179) (cachedGrid 30 179) base30_179 &&
      basicTree 30 179 base30_179) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_179 : Prepared 30 179 := Or.inr ⟨base30_179,init30_179⟩
def base30_180 : Nat := baseWord 30 180
theorem init30_180 : initialOK (boxAt 30 180) (cachedGrid 30 180) base30_180 = true ∧
    basicTree 30 180 base30_180 = true := by
  have h : (initialOK (boxAt 30 180) (cachedGrid 30 180) base30_180 &&
      basicTree 30 180 base30_180) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_180 : Prepared 30 180 := Or.inr ⟨base30_180,init30_180⟩
def base30_181 : Nat := baseWord 30 181
theorem init30_181 : initialOK (boxAt 30 181) (cachedGrid 30 181) base30_181 = true ∧
    basicTree 30 181 base30_181 = true := by
  have h : (initialOK (boxAt 30 181) (cachedGrid 30 181) base30_181 &&
      basicTree 30 181 base30_181) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_181 : Prepared 30 181 := Or.inr ⟨base30_181,init30_181⟩
def base30_182 : Nat := baseWord 30 182
theorem init30_182 : initialOK (boxAt 30 182) (cachedGrid 30 182) base30_182 = true ∧
    basicTree 30 182 base30_182 = true := by
  have h : (initialOK (boxAt 30 182) (cachedGrid 30 182) base30_182 &&
      basicTree 30 182 base30_182) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_182 : Prepared 30 182 := Or.inr ⟨base30_182,init30_182⟩
def base30_183 : Nat := baseWord 30 183
theorem init30_183 : initialOK (boxAt 30 183) (cachedGrid 30 183) base30_183 = true ∧
    basicTree 30 183 base30_183 = true := by
  have h : (initialOK (boxAt 30 183) (cachedGrid 30 183) base30_183 &&
      basicTree 30 183 base30_183) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_183 : Prepared 30 183 := Or.inr ⟨base30_183,init30_183⟩
def base30_184 : Nat := baseWord 30 184
theorem init30_184 : initialOK (boxAt 30 184) (cachedGrid 30 184) base30_184 = true ∧
    basicTree 30 184 base30_184 = true := by
  have h : (initialOK (boxAt 30 184) (cachedGrid 30 184) base30_184 &&
      basicTree 30 184 base30_184) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_184 : Prepared 30 184 := Or.inr ⟨base30_184,init30_184⟩
def base30_185 : Nat := baseWord 30 185
theorem init30_185 : initialOK (boxAt 30 185) (cachedGrid 30 185) base30_185 = true ∧
    basicTree 30 185 base30_185 = true := by
  have h : (initialOK (boxAt 30 185) (cachedGrid 30 185) base30_185 &&
      basicTree 30 185 base30_185) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_185 : Prepared 30 185 := Or.inr ⟨base30_185,init30_185⟩
def base30_186 : Nat := baseWord 30 186
theorem init30_186 : initialOK (boxAt 30 186) (cachedGrid 30 186) base30_186 = true ∧
    basicTree 30 186 base30_186 = true := by
  have h : (initialOK (boxAt 30 186) (cachedGrid 30 186) base30_186 &&
      basicTree 30 186 base30_186) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_186 : Prepared 30 186 := Or.inr ⟨base30_186,init30_186⟩
def base30_187 : Nat := baseWord 30 187
theorem init30_187 : initialOK (boxAt 30 187) (cachedGrid 30 187) base30_187 = true ∧
    basicTree 30 187 base30_187 = true := by
  have h : (initialOK (boxAt 30 187) (cachedGrid 30 187) base30_187 &&
      basicTree 30 187 base30_187) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_187 : Prepared 30 187 := Or.inr ⟨base30_187,init30_187⟩
def base30_188 : Nat := baseWord 30 188
theorem init30_188 : initialOK (boxAt 30 188) (cachedGrid 30 188) base30_188 = true ∧
    basicTree 30 188 base30_188 = true := by
  have h : (initialOK (boxAt 30 188) (cachedGrid 30 188) base30_188 &&
      basicTree 30 188 base30_188) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_188 : Prepared 30 188 := Or.inr ⟨base30_188,init30_188⟩
def base30_189 : Nat := baseWord 30 189
theorem init30_189 : initialOK (boxAt 30 189) (cachedGrid 30 189) base30_189 = true ∧
    basicTree 30 189 base30_189 = true := by
  have h : (initialOK (boxAt 30 189) (cachedGrid 30 189) base30_189 &&
      basicTree 30 189 base30_189) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_189 : Prepared 30 189 := Or.inr ⟨base30_189,init30_189⟩
def base30_190 : Nat := baseWord 30 190
theorem init30_190 : initialOK (boxAt 30 190) (cachedGrid 30 190) base30_190 = true ∧
    basicTree 30 190 base30_190 = true := by
  have h : (initialOK (boxAt 30 190) (cachedGrid 30 190) base30_190 &&
      basicTree 30 190 base30_190) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_190 : Prepared 30 190 := Or.inr ⟨base30_190,init30_190⟩
def base30_191 : Nat := baseWord 30 191
theorem init30_191 : initialOK (boxAt 30 191) (cachedGrid 30 191) base30_191 = true ∧
    basicTree 30 191 base30_191 = true := by
  have h : (initialOK (boxAt 30 191) (cachedGrid 30 191) base30_191 &&
      basicTree 30 191 base30_191) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_191 : Prepared 30 191 := Or.inr ⟨base30_191,init30_191⟩

end Stage8Universal.D512
