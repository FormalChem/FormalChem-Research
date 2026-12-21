import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep46_176 : Prepared 46 176 := Or.inl (by decide +kernel)
theorem prep46_177 : Prepared 46 177 := Or.inl (by decide +kernel)
theorem prep46_178 : Prepared 46 178 := Or.inl (by decide +kernel)
theorem prep46_179 : Prepared 46 179 := Or.inl (by decide +kernel)
theorem prep46_180 : Prepared 46 180 := Or.inl (by decide +kernel)
theorem prep46_181 : Prepared 46 181 := Or.inl (by decide +kernel)
theorem prep46_182 : Prepared 46 182 := Or.inl (by decide +kernel)
theorem prep46_183 : Prepared 46 183 := Or.inl (by decide +kernel)
theorem prep46_184 : Prepared 46 184 := Or.inl (by decide +kernel)
theorem prep46_185 : Prepared 46 185 := Or.inl (by decide +kernel)
theorem prep46_186 : Prepared 46 186 := Or.inl (by decide +kernel)
def base46_187 : Nat := baseWord 46 187
theorem init46_187 : initialOK (boxAt 46 187) (cachedGrid 46 187) base46_187 = true ∧
    basicTree 46 187 base46_187 = true := by
  have h : (initialOK (boxAt 46 187) (cachedGrid 46 187) base46_187 &&
      basicTree 46 187 base46_187) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 187 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_187 : Prepared 46 187 := Or.inr ⟨base46_187,init46_187⟩
def base46_188 : Nat := baseWord 46 188
theorem init46_188 : initialOK (boxAt 46 188) (cachedGrid 46 188) base46_188 = true ∧
    basicTree 46 188 base46_188 = true := by
  have h : (initialOK (boxAt 46 188) (cachedGrid 46 188) base46_188 &&
      basicTree 46 188 base46_188) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_188 : Prepared 46 188 := Or.inr ⟨base46_188,init46_188⟩
def base46_189 : Nat := baseWord 46 189
theorem init46_189 : initialOK (boxAt 46 189) (cachedGrid 46 189) base46_189 = true ∧
    basicTree 46 189 base46_189 = true := by
  have h : (initialOK (boxAt 46 189) (cachedGrid 46 189) base46_189 &&
      basicTree 46 189 base46_189) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_189 : Prepared 46 189 := Or.inr ⟨base46_189,init46_189⟩
def base46_190 : Nat := baseWord 46 190
theorem init46_190 : initialOK (boxAt 46 190) (cachedGrid 46 190) base46_190 = true ∧
    basicTree 46 190 base46_190 = true := by
  have h : (initialOK (boxAt 46 190) (cachedGrid 46 190) base46_190 &&
      basicTree 46 190 base46_190) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_190 : Prepared 46 190 := Or.inr ⟨base46_190,init46_190⟩
def base46_191 : Nat := baseWord 46 191
theorem init46_191 : initialOK (boxAt 46 191) (cachedGrid 46 191) base46_191 = true ∧
    basicTree 46 191 base46_191 = true := by
  have h : (initialOK (boxAt 46 191) (cachedGrid 46 191) base46_191 &&
      basicTree 46 191 base46_191) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_191 : Prepared 46 191 := Or.inr ⟨base46_191,init46_191⟩

end Stage8Universal.D512
