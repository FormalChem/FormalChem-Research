import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep47_176 : Prepared 47 176 := Or.inl (by decide +kernel)
theorem prep47_177 : Prepared 47 177 := Or.inl (by decide +kernel)
theorem prep47_178 : Prepared 47 178 := Or.inl (by decide +kernel)
theorem prep47_179 : Prepared 47 179 := Or.inl (by decide +kernel)
theorem prep47_180 : Prepared 47 180 := Or.inl (by decide +kernel)
theorem prep47_181 : Prepared 47 181 := Or.inl (by decide +kernel)
theorem prep47_182 : Prepared 47 182 := Or.inl (by decide +kernel)
theorem prep47_183 : Prepared 47 183 := Or.inl (by decide +kernel)
theorem prep47_184 : Prepared 47 184 := Or.inl (by decide +kernel)
theorem prep47_185 : Prepared 47 185 := Or.inl (by decide +kernel)
theorem prep47_186 : Prepared 47 186 := Or.inl (by decide +kernel)
theorem prep47_187 : Prepared 47 187 := Or.inl (by decide +kernel)
def base47_188 : Nat := baseWord 47 188
theorem init47_188 : initialOK (boxAt 47 188) (cachedGrid 47 188) base47_188 = true ∧
    basicTree 47 188 base47_188 = true := by
  have h : (initialOK (boxAt 47 188) (cachedGrid 47 188) base47_188 &&
      basicTree 47 188 base47_188) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 188 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_188 : Prepared 47 188 := Or.inr ⟨base47_188,init47_188⟩
def base47_189 : Nat := baseWord 47 189
theorem init47_189 : initialOK (boxAt 47 189) (cachedGrid 47 189) base47_189 = true ∧
    basicTree 47 189 base47_189 = true := by
  have h : (initialOK (boxAt 47 189) (cachedGrid 47 189) base47_189 &&
      basicTree 47 189 base47_189) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 189 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_189 : Prepared 47 189 := Or.inr ⟨base47_189,init47_189⟩
def base47_190 : Nat := baseWord 47 190
theorem init47_190 : initialOK (boxAt 47 190) (cachedGrid 47 190) base47_190 = true ∧
    basicTree 47 190 base47_190 = true := by
  have h : (initialOK (boxAt 47 190) (cachedGrid 47 190) base47_190 &&
      basicTree 47 190 base47_190) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_190 : Prepared 47 190 := Or.inr ⟨base47_190,init47_190⟩
def base47_191 : Nat := baseWord 47 191
theorem init47_191 : initialOK (boxAt 47 191) (cachedGrid 47 191) base47_191 = true ∧
    basicTree 47 191 base47_191 = true := by
  have h : (initialOK (boxAt 47 191) (cachedGrid 47 191) base47_191 &&
      basicTree 47 191 base47_191) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_191 : Prepared 47 191 := Or.inr ⟨base47_191,init47_191⟩

end Stage8Universal.D512
