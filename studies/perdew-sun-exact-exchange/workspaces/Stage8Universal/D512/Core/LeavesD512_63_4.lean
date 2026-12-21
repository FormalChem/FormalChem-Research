import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base63_64 : Nat := baseWord 63 64
theorem init63_64 : initialOK (boxAt 63 64) (cachedGrid 63 64) base63_64 = true ∧
    basicTree 63 64 base63_64 = true := by
  have h : (initialOK (boxAt 63 64) (cachedGrid 63 64) base63_64 &&
      basicTree 63 64 base63_64) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_64 : Prepared 63 64 := Or.inr ⟨base63_64,init63_64⟩
def base63_65 : Nat := baseWord 63 65
theorem init63_65 : initialOK (boxAt 63 65) (cachedGrid 63 65) base63_65 = true ∧
    basicTree 63 65 base63_65 = true := by
  have h : (initialOK (boxAt 63 65) (cachedGrid 63 65) base63_65 &&
      basicTree 63 65 base63_65) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_65 : Prepared 63 65 := Or.inr ⟨base63_65,init63_65⟩
def base63_66 : Nat := baseWord 63 66
theorem init63_66 : initialOK (boxAt 63 66) (cachedGrid 63 66) base63_66 = true ∧
    basicTree 63 66 base63_66 = true := by
  have h : (initialOK (boxAt 63 66) (cachedGrid 63 66) base63_66 &&
      basicTree 63 66 base63_66) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_66 : Prepared 63 66 := Or.inr ⟨base63_66,init63_66⟩
theorem prep63_67 : Prepared 63 67 := Or.inl (by decide +kernel)
theorem prep63_68 : Prepared 63 68 := Or.inl (by decide +kernel)
theorem prep63_69 : Prepared 63 69 := Or.inl (by decide +kernel)
theorem prep63_70 : Prepared 63 70 := Or.inl (by decide +kernel)
theorem prep63_71 : Prepared 63 71 := Or.inl (by decide +kernel)
theorem prep63_72 : Prepared 63 72 := Or.inl (by decide +kernel)
theorem prep63_73 : Prepared 63 73 := Or.inl (by decide +kernel)
theorem prep63_74 : Prepared 63 74 := Or.inl (by decide +kernel)
theorem prep63_75 : Prepared 63 75 := Or.inl (by decide +kernel)
theorem prep63_76 : Prepared 63 76 := Or.inl (by decide +kernel)
theorem prep63_77 : Prepared 63 77 := Or.inl (by decide +kernel)
theorem prep63_78 : Prepared 63 78 := Or.inl (by decide +kernel)
theorem prep63_79 : Prepared 63 79 := Or.inl (by decide +kernel)

end Stage8Universal.D512
