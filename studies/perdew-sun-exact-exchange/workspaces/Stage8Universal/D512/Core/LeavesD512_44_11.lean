import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep44_176 : Prepared 44 176 := Or.inl (by decide +kernel)
theorem prep44_177 : Prepared 44 177 := Or.inl (by decide +kernel)
theorem prep44_178 : Prepared 44 178 := Or.inl (by decide +kernel)
theorem prep44_179 : Prepared 44 179 := Or.inl (by decide +kernel)
theorem prep44_180 : Prepared 44 180 := Or.inl (by decide +kernel)
theorem prep44_181 : Prepared 44 181 := Or.inl (by decide +kernel)
theorem prep44_182 : Prepared 44 182 := Or.inl (by decide +kernel)
theorem prep44_183 : Prepared 44 183 := Or.inl (by decide +kernel)
def base44_184 : Nat := baseWord 44 184
theorem init44_184 : initialOK (boxAt 44 184) (cachedGrid 44 184) base44_184 = true ∧
    basicTree 44 184 base44_184 = true := by
  have h : (initialOK (boxAt 44 184) (cachedGrid 44 184) base44_184 &&
      basicTree 44 184 base44_184) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 184 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_184 : Prepared 44 184 := Or.inr ⟨base44_184,init44_184⟩
def base44_185 : Nat := baseWord 44 185
theorem init44_185 : initialOK (boxAt 44 185) (cachedGrid 44 185) base44_185 = true ∧
    basicTree 44 185 base44_185 = true := by
  have h : (initialOK (boxAt 44 185) (cachedGrid 44 185) base44_185 &&
      basicTree 44 185 base44_185) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 185 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_185 : Prepared 44 185 := Or.inr ⟨base44_185,init44_185⟩
def base44_186 : Nat := baseWord 44 186
theorem init44_186 : initialOK (boxAt 44 186) (cachedGrid 44 186) base44_186 = true ∧
    basicTree 44 186 base44_186 = true := by
  have h : (initialOK (boxAt 44 186) (cachedGrid 44 186) base44_186 &&
      basicTree 44 186 base44_186) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 186 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_186 : Prepared 44 186 := Or.inr ⟨base44_186,init44_186⟩
def base44_187 : Nat := baseWord 44 187
theorem init44_187 : initialOK (boxAt 44 187) (cachedGrid 44 187) base44_187 = true ∧
    basicTree 44 187 base44_187 = true := by
  have h : (initialOK (boxAt 44 187) (cachedGrid 44 187) base44_187 &&
      basicTree 44 187 base44_187) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_187 : Prepared 44 187 := Or.inr ⟨base44_187,init44_187⟩
def base44_188 : Nat := baseWord 44 188
theorem init44_188 : initialOK (boxAt 44 188) (cachedGrid 44 188) base44_188 = true ∧
    basicTree 44 188 base44_188 = true := by
  have h : (initialOK (boxAt 44 188) (cachedGrid 44 188) base44_188 &&
      basicTree 44 188 base44_188) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_188 : Prepared 44 188 := Or.inr ⟨base44_188,init44_188⟩
def base44_189 : Nat := baseWord 44 189
theorem init44_189 : initialOK (boxAt 44 189) (cachedGrid 44 189) base44_189 = true ∧
    basicTree 44 189 base44_189 = true := by
  have h : (initialOK (boxAt 44 189) (cachedGrid 44 189) base44_189 &&
      basicTree 44 189 base44_189) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_189 : Prepared 44 189 := Or.inr ⟨base44_189,init44_189⟩
def base44_190 : Nat := baseWord 44 190
theorem init44_190 : initialOK (boxAt 44 190) (cachedGrid 44 190) base44_190 = true ∧
    basicTree 44 190 base44_190 = true := by
  have h : (initialOK (boxAt 44 190) (cachedGrid 44 190) base44_190 &&
      basicTree 44 190 base44_190) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_190 : Prepared 44 190 := Or.inr ⟨base44_190,init44_190⟩
def base44_191 : Nat := baseWord 44 191
theorem init44_191 : initialOK (boxAt 44 191) (cachedGrid 44 191) base44_191 = true ∧
    basicTree 44 191 base44_191 = true := by
  have h : (initialOK (boxAt 44 191) (cachedGrid 44 191) base44_191 &&
      basicTree 44 191 base44_191) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_191 : Prepared 44 191 := Or.inr ⟨base44_191,init44_191⟩

end Stage8Universal.D512
