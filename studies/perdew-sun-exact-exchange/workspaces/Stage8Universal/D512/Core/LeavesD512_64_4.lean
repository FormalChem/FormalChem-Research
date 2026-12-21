import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base64_64 : Nat := baseWord 64 64
theorem init64_64 : initialOK (boxAt 64 64) (cachedGrid 64 64) base64_64 = true ∧
    basicTree 64 64 base64_64 = true := by
  have h : (initialOK (boxAt 64 64) (cachedGrid 64 64) base64_64 &&
      basicTree 64 64 base64_64) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_64 : Prepared 64 64 := Or.inr ⟨base64_64,init64_64⟩
theorem prep64_65 : Prepared 64 65 := Or.inl (by decide +kernel)
theorem prep64_66 : Prepared 64 66 := Or.inl (by decide +kernel)
theorem prep64_67 : Prepared 64 67 := Or.inl (by decide +kernel)
theorem prep64_68 : Prepared 64 68 := Or.inl (by decide +kernel)
theorem prep64_69 : Prepared 64 69 := Or.inl (by decide +kernel)
theorem prep64_70 : Prepared 64 70 := Or.inl (by decide +kernel)
theorem prep64_71 : Prepared 64 71 := Or.inl (by decide +kernel)
theorem prep64_72 : Prepared 64 72 := Or.inl (by decide +kernel)
theorem prep64_73 : Prepared 64 73 := Or.inl (by decide +kernel)
theorem prep64_74 : Prepared 64 74 := Or.inl (by decide +kernel)
theorem prep64_75 : Prepared 64 75 := Or.inl (by decide +kernel)
theorem prep64_76 : Prepared 64 76 := Or.inl (by decide +kernel)
theorem prep64_77 : Prepared 64 77 := Or.inl (by decide +kernel)
theorem prep64_78 : Prepared 64 78 := Or.inl (by decide +kernel)
theorem prep64_79 : Prepared 64 79 := Or.inl (by decide +kernel)

end Stage8Universal.D512
