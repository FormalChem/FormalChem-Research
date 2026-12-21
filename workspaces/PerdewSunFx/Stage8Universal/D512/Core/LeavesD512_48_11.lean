import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep48_176 : Prepared 48 176 := Or.inl (by decide +kernel)
theorem prep48_177 : Prepared 48 177 := Or.inl (by decide +kernel)
theorem prep48_178 : Prepared 48 178 := Or.inl (by decide +kernel)
theorem prep48_179 : Prepared 48 179 := Or.inl (by decide +kernel)
theorem prep48_180 : Prepared 48 180 := Or.inl (by decide +kernel)
theorem prep48_181 : Prepared 48 181 := Or.inl (by decide +kernel)
theorem prep48_182 : Prepared 48 182 := Or.inl (by decide +kernel)
theorem prep48_183 : Prepared 48 183 := Or.inl (by decide +kernel)
theorem prep48_184 : Prepared 48 184 := Or.inl (by decide +kernel)
theorem prep48_185 : Prepared 48 185 := Or.inl (by decide +kernel)
theorem prep48_186 : Prepared 48 186 := Or.inl (by decide +kernel)
theorem prep48_187 : Prepared 48 187 := Or.inl (by decide +kernel)
theorem prep48_188 : Prepared 48 188 := Or.inl (by decide +kernel)
theorem prep48_189 : Prepared 48 189 := Or.inl (by decide +kernel)
def base48_190 : Nat := baseWord 48 190
theorem init48_190 : initialOK (boxAt 48 190) (cachedGrid 48 190) base48_190 = true ∧
    basicTree 48 190 base48_190 = true := by
  have h : (initialOK (boxAt 48 190) (cachedGrid 48 190) base48_190 &&
      basicTree 48 190 base48_190) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 190 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_190 : Prepared 48 190 := Or.inr ⟨base48_190,init48_190⟩
def base48_191 : Nat := baseWord 48 191
theorem init48_191 : initialOK (boxAt 48 191) (cachedGrid 48 191) base48_191 = true ∧
    basicTree 48 191 base48_191 = true := by
  have h : (initialOK (boxAt 48 191) (cachedGrid 48 191) base48_191 &&
      basicTree 48 191 base48_191) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 191 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_191 : Prepared 48 191 := Or.inr ⟨base48_191,init48_191⟩

end Stage8Universal.D512
