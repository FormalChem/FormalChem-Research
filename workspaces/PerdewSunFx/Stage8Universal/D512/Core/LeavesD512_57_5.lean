import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base57_80 : Nat := baseWord 57 80
theorem init57_80 : initialOK (boxAt 57 80) (cachedGrid 57 80) base57_80 = true ∧
    basicTree 57 80 base57_80 = true := by
  have h : (initialOK (boxAt 57 80) (cachedGrid 57 80) base57_80 &&
      basicTree 57 80 base57_80) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_80 : Prepared 57 80 := Or.inr ⟨base57_80,init57_80⟩
def base57_81 : Nat := baseWord 57 81
theorem init57_81 : initialOK (boxAt 57 81) (cachedGrid 57 81) base57_81 = true ∧
    basicTree 57 81 base57_81 = true := by
  have h : (initialOK (boxAt 57 81) (cachedGrid 57 81) base57_81 &&
      basicTree 57 81 base57_81) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_81 : Prepared 57 81 := Or.inr ⟨base57_81,init57_81⟩
theorem prep57_82 : Prepared 57 82 := Or.inl (by decide +kernel)
theorem prep57_83 : Prepared 57 83 := Or.inl (by decide +kernel)
theorem prep57_84 : Prepared 57 84 := Or.inl (by decide +kernel)
theorem prep57_85 : Prepared 57 85 := Or.inl (by decide +kernel)
theorem prep57_86 : Prepared 57 86 := Or.inl (by decide +kernel)
theorem prep57_87 : Prepared 57 87 := Or.inl (by decide +kernel)
theorem prep57_88 : Prepared 57 88 := Or.inl (by decide +kernel)
theorem prep57_89 : Prepared 57 89 := Or.inl (by decide +kernel)
theorem prep57_90 : Prepared 57 90 := Or.inl (by decide +kernel)
theorem prep57_91 : Prepared 57 91 := Or.inl (by decide +kernel)
theorem prep57_92 : Prepared 57 92 := Or.inl (by decide +kernel)
theorem prep57_93 : Prepared 57 93 := Or.inl (by decide +kernel)
theorem prep57_94 : Prepared 57 94 := Or.inl (by decide +kernel)
theorem prep57_95 : Prepared 57 95 := Or.inl (by decide +kernel)

end Stage8Universal.D512
