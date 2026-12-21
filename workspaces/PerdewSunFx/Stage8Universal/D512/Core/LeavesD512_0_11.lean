import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_176 : Nat := baseWord 0 176
theorem init0_176 : initialOK (boxAt 0 176) (cachedGrid 0 176) base0_176 = true ∧
    basicTree 0 176 base0_176 = true := by
  have h : (initialOK (boxAt 0 176) (cachedGrid 0 176) base0_176 &&
      basicTree 0 176 base0_176) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 176 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_176 : Prepared 0 176 := Or.inr ⟨base0_176,init0_176⟩
def base0_177 : Nat := baseWord 0 177
theorem init0_177 : initialOK (boxAt 0 177) (cachedGrid 0 177) base0_177 = true ∧
    basicTree 0 177 base0_177 = true := by
  have h : (initialOK (boxAt 0 177) (cachedGrid 0 177) base0_177 &&
      basicTree 0 177 base0_177) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 177 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_177 : Prepared 0 177 := Or.inr ⟨base0_177,init0_177⟩
def base0_178 : Nat := baseWord 0 178
theorem init0_178 : initialOK (boxAt 0 178) (cachedGrid 0 178) base0_178 = true ∧
    basicTree 0 178 base0_178 = true := by
  have h : (initialOK (boxAt 0 178) (cachedGrid 0 178) base0_178 &&
      basicTree 0 178 base0_178) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 178 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_178 : Prepared 0 178 := Or.inr ⟨base0_178,init0_178⟩
def base0_179 : Nat := baseWord 0 179
theorem init0_179 : initialOK (boxAt 0 179) (cachedGrid 0 179) base0_179 = true ∧
    basicTree 0 179 base0_179 = true := by
  have h : (initialOK (boxAt 0 179) (cachedGrid 0 179) base0_179 &&
      basicTree 0 179 base0_179) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 179 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_179 : Prepared 0 179 := Or.inr ⟨base0_179,init0_179⟩
def base0_180 : Nat := baseWord 0 180
theorem init0_180 : initialOK (boxAt 0 180) (cachedGrid 0 180) base0_180 = true ∧
    basicTree 0 180 base0_180 = true := by
  have h : (initialOK (boxAt 0 180) (cachedGrid 0 180) base0_180 &&
      basicTree 0 180 base0_180) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 180 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_180 : Prepared 0 180 := Or.inr ⟨base0_180,init0_180⟩
def base0_181 : Nat := baseWord 0 181
theorem init0_181 : initialOK (boxAt 0 181) (cachedGrid 0 181) base0_181 = true ∧
    basicTree 0 181 base0_181 = true := by
  have h : (initialOK (boxAt 0 181) (cachedGrid 0 181) base0_181 &&
      basicTree 0 181 base0_181) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 181 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_181 : Prepared 0 181 := Or.inr ⟨base0_181,init0_181⟩
def base0_182 : Nat := baseWord 0 182
theorem init0_182 : initialOK (boxAt 0 182) (cachedGrid 0 182) base0_182 = true ∧
    basicTree 0 182 base0_182 = true := by
  have h : (initialOK (boxAt 0 182) (cachedGrid 0 182) base0_182 &&
      basicTree 0 182 base0_182) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 182 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_182 : Prepared 0 182 := Or.inr ⟨base0_182,init0_182⟩
def base0_183 : Nat := baseWord 0 183
theorem init0_183 : initialOK (boxAt 0 183) (cachedGrid 0 183) base0_183 = true ∧
    basicTree 0 183 base0_183 = true := by
  have h : (initialOK (boxAt 0 183) (cachedGrid 0 183) base0_183 &&
      basicTree 0 183 base0_183) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 183 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_183 : Prepared 0 183 := Or.inr ⟨base0_183,init0_183⟩
def base0_184 : Nat := baseWord 0 184
theorem init0_184 : initialOK (boxAt 0 184) (cachedGrid 0 184) base0_184 = true ∧
    basicTree 0 184 base0_184 = true := by
  have h : (initialOK (boxAt 0 184) (cachedGrid 0 184) base0_184 &&
      basicTree 0 184 base0_184) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_184 : Prepared 0 184 := Or.inr ⟨base0_184,init0_184⟩
def base0_185 : Nat := baseWord 0 185
theorem init0_185 : initialOK (boxAt 0 185) (cachedGrid 0 185) base0_185 = true ∧
    basicTree 0 185 base0_185 = true := by
  have h : (initialOK (boxAt 0 185) (cachedGrid 0 185) base0_185 &&
      basicTree 0 185 base0_185) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_185 : Prepared 0 185 := Or.inr ⟨base0_185,init0_185⟩
def base0_186 : Nat := baseWord 0 186
theorem init0_186 : initialOK (boxAt 0 186) (cachedGrid 0 186) base0_186 = true ∧
    basicTree 0 186 base0_186 = true := by
  have h : (initialOK (boxAt 0 186) (cachedGrid 0 186) base0_186 &&
      basicTree 0 186 base0_186) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_186 : Prepared 0 186 := Or.inr ⟨base0_186,init0_186⟩
def base0_187 : Nat := baseWord 0 187
theorem init0_187 : initialOK (boxAt 0 187) (cachedGrid 0 187) base0_187 = true ∧
    basicTree 0 187 base0_187 = true := by
  have h : (initialOK (boxAt 0 187) (cachedGrid 0 187) base0_187 &&
      basicTree 0 187 base0_187) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_187 : Prepared 0 187 := Or.inr ⟨base0_187,init0_187⟩
def base0_188 : Nat := baseWord 0 188
theorem init0_188 : initialOK (boxAt 0 188) (cachedGrid 0 188) base0_188 = true ∧
    basicTree 0 188 base0_188 = true := by
  have h : (initialOK (boxAt 0 188) (cachedGrid 0 188) base0_188 &&
      basicTree 0 188 base0_188) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_188 : Prepared 0 188 := Or.inr ⟨base0_188,init0_188⟩
def base0_189 : Nat := baseWord 0 189
theorem init0_189 : initialOK (boxAt 0 189) (cachedGrid 0 189) base0_189 = true ∧
    basicTree 0 189 base0_189 = true := by
  have h : (initialOK (boxAt 0 189) (cachedGrid 0 189) base0_189 &&
      basicTree 0 189 base0_189) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_189 : Prepared 0 189 := Or.inr ⟨base0_189,init0_189⟩
def base0_190 : Nat := baseWord 0 190
theorem init0_190 : initialOK (boxAt 0 190) (cachedGrid 0 190) base0_190 = true ∧
    basicTree 0 190 base0_190 = true := by
  have h : (initialOK (boxAt 0 190) (cachedGrid 0 190) base0_190 &&
      basicTree 0 190 base0_190) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_190 : Prepared 0 190 := Or.inr ⟨base0_190,init0_190⟩
def base0_191 : Nat := baseWord 0 191
theorem init0_191 : initialOK (boxAt 0 191) (cachedGrid 0 191) base0_191 = true ∧
    basicTree 0 191 base0_191 = true := by
  have h : (initialOK (boxAt 0 191) (cachedGrid 0 191) base0_191 &&
      basicTree 0 191 base0_191) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_191 : Prepared 0 191 := Or.inr ⟨base0_191,init0_191⟩

end Stage8Universal.D512
