import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base56_80 : Nat := baseWord 56 80
theorem init56_80 : initialOK (boxAt 56 80) (cachedGrid 56 80) base56_80 = true ∧
    basicTree 56 80 base56_80 = true := by
  have h : (initialOK (boxAt 56 80) (cachedGrid 56 80) base56_80 &&
      basicTree 56 80 base56_80) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_80 : Prepared 56 80 := Or.inr ⟨base56_80,init56_80⟩
def base56_81 : Nat := baseWord 56 81
theorem init56_81 : initialOK (boxAt 56 81) (cachedGrid 56 81) base56_81 = true ∧
    basicTree 56 81 base56_81 = true := by
  have h : (initialOK (boxAt 56 81) (cachedGrid 56 81) base56_81 &&
      basicTree 56 81 base56_81) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_81 : Prepared 56 81 := Or.inr ⟨base56_81,init56_81⟩
def base56_82 : Nat := baseWord 56 82
theorem init56_82 : initialOK (boxAt 56 82) (cachedGrid 56 82) base56_82 = true ∧
    basicTree 56 82 base56_82 = true := by
  have h : (initialOK (boxAt 56 82) (cachedGrid 56 82) base56_82 &&
      basicTree 56 82 base56_82) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_82 : Prepared 56 82 := Or.inr ⟨base56_82,init56_82⟩
def base56_83 : Nat := baseWord 56 83
theorem init56_83 : initialOK (boxAt 56 83) (cachedGrid 56 83) base56_83 = true ∧
    basicTree 56 83 base56_83 = true := by
  have h : (initialOK (boxAt 56 83) (cachedGrid 56 83) base56_83 &&
      basicTree 56 83 base56_83) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_83 : Prepared 56 83 := Or.inr ⟨base56_83,init56_83⟩
theorem prep56_84 : Prepared 56 84 := Or.inl (by decide +kernel)
theorem prep56_85 : Prepared 56 85 := Or.inl (by decide +kernel)
theorem prep56_86 : Prepared 56 86 := Or.inl (by decide +kernel)
theorem prep56_87 : Prepared 56 87 := Or.inl (by decide +kernel)
theorem prep56_88 : Prepared 56 88 := Or.inl (by decide +kernel)
theorem prep56_89 : Prepared 56 89 := Or.inl (by decide +kernel)
theorem prep56_90 : Prepared 56 90 := Or.inl (by decide +kernel)
theorem prep56_91 : Prepared 56 91 := Or.inl (by decide +kernel)
theorem prep56_92 : Prepared 56 92 := Or.inl (by decide +kernel)
theorem prep56_93 : Prepared 56 93 := Or.inl (by decide +kernel)
theorem prep56_94 : Prepared 56 94 := Or.inl (by decide +kernel)
theorem prep56_95 : Prepared 56 95 := Or.inl (by decide +kernel)

end Stage8Universal.D512
