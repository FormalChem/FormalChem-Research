import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base62_64 : Nat := baseWord 62 64
theorem init62_64 : initialOK (boxAt 62 64) (cachedGrid 62 64) base62_64 = true ∧
    basicTree 62 64 base62_64 = true := by
  have h : (initialOK (boxAt 62 64) (cachedGrid 62 64) base62_64 &&
      basicTree 62 64 base62_64) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_64 : Prepared 62 64 := Or.inr ⟨base62_64,init62_64⟩
def base62_65 : Nat := baseWord 62 65
theorem init62_65 : initialOK (boxAt 62 65) (cachedGrid 62 65) base62_65 = true ∧
    basicTree 62 65 base62_65 = true := by
  have h : (initialOK (boxAt 62 65) (cachedGrid 62 65) base62_65 &&
      basicTree 62 65 base62_65) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_65 : Prepared 62 65 := Or.inr ⟨base62_65,init62_65⟩
def base62_66 : Nat := baseWord 62 66
theorem init62_66 : initialOK (boxAt 62 66) (cachedGrid 62 66) base62_66 = true ∧
    basicTree 62 66 base62_66 = true := by
  have h : (initialOK (boxAt 62 66) (cachedGrid 62 66) base62_66 &&
      basicTree 62 66 base62_66) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_66 : Prepared 62 66 := Or.inr ⟨base62_66,init62_66⟩
def base62_67 : Nat := baseWord 62 67
theorem init62_67 : initialOK (boxAt 62 67) (cachedGrid 62 67) base62_67 = true ∧
    basicTree 62 67 base62_67 = true := by
  have h : (initialOK (boxAt 62 67) (cachedGrid 62 67) base62_67 &&
      basicTree 62 67 base62_67) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_67 : Prepared 62 67 := Or.inr ⟨base62_67,init62_67⟩
def base62_68 : Nat := baseWord 62 68
theorem init62_68 : initialOK (boxAt 62 68) (cachedGrid 62 68) base62_68 = true ∧
    basicTree 62 68 base62_68 = true := by
  have h : (initialOK (boxAt 62 68) (cachedGrid 62 68) base62_68 &&
      basicTree 62 68 base62_68) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_68 : Prepared 62 68 := Or.inr ⟨base62_68,init62_68⟩
def base62_69 : Nat := baseWord 62 69
theorem init62_69 : initialOK (boxAt 62 69) (cachedGrid 62 69) base62_69 = true ∧
    basicTree 62 69 base62_69 = true := by
  have h : (initialOK (boxAt 62 69) (cachedGrid 62 69) base62_69 &&
      basicTree 62 69 base62_69) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_69 : Prepared 62 69 := Or.inr ⟨base62_69,init62_69⟩
theorem prep62_70 : Prepared 62 70 := Or.inl (by decide +kernel)
theorem prep62_71 : Prepared 62 71 := Or.inl (by decide +kernel)
theorem prep62_72 : Prepared 62 72 := Or.inl (by decide +kernel)
theorem prep62_73 : Prepared 62 73 := Or.inl (by decide +kernel)
theorem prep62_74 : Prepared 62 74 := Or.inl (by decide +kernel)
theorem prep62_75 : Prepared 62 75 := Or.inl (by decide +kernel)
theorem prep62_76 : Prepared 62 76 := Or.inl (by decide +kernel)
theorem prep62_77 : Prepared 62 77 := Or.inl (by decide +kernel)
theorem prep62_78 : Prepared 62 78 := Or.inl (by decide +kernel)
theorem prep62_79 : Prepared 62 79 := Or.inl (by decide +kernel)

end Stage8Universal.D512
