import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base55_80 : Nat := baseWord 55 80
theorem init55_80 : initialOK (boxAt 55 80) (cachedGrid 55 80) base55_80 = true ∧
    basicTree 55 80 base55_80 = true := by
  have h : (initialOK (boxAt 55 80) (cachedGrid 55 80) base55_80 &&
      basicTree 55 80 base55_80) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_80 : Prepared 55 80 := Or.inr ⟨base55_80,init55_80⟩
def base55_81 : Nat := baseWord 55 81
theorem init55_81 : initialOK (boxAt 55 81) (cachedGrid 55 81) base55_81 = true ∧
    basicTree 55 81 base55_81 = true := by
  have h : (initialOK (boxAt 55 81) (cachedGrid 55 81) base55_81 &&
      basicTree 55 81 base55_81) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_81 : Prepared 55 81 := Or.inr ⟨base55_81,init55_81⟩
def base55_82 : Nat := baseWord 55 82
theorem init55_82 : initialOK (boxAt 55 82) (cachedGrid 55 82) base55_82 = true ∧
    basicTree 55 82 base55_82 = true := by
  have h : (initialOK (boxAt 55 82) (cachedGrid 55 82) base55_82 &&
      basicTree 55 82 base55_82) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_82 : Prepared 55 82 := Or.inr ⟨base55_82,init55_82⟩
def base55_83 : Nat := baseWord 55 83
theorem init55_83 : initialOK (boxAt 55 83) (cachedGrid 55 83) base55_83 = true ∧
    basicTree 55 83 base55_83 = true := by
  have h : (initialOK (boxAt 55 83) (cachedGrid 55 83) base55_83 &&
      basicTree 55 83 base55_83) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_83 : Prepared 55 83 := Or.inr ⟨base55_83,init55_83⟩
def base55_84 : Nat := baseWord 55 84
theorem init55_84 : initialOK (boxAt 55 84) (cachedGrid 55 84) base55_84 = true ∧
    basicTree 55 84 base55_84 = true := by
  have h : (initialOK (boxAt 55 84) (cachedGrid 55 84) base55_84 &&
      basicTree 55 84 base55_84) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_84 : Prepared 55 84 := Or.inr ⟨base55_84,init55_84⟩
def base55_85 : Nat := baseWord 55 85
theorem init55_85 : initialOK (boxAt 55 85) (cachedGrid 55 85) base55_85 = true ∧
    basicTree 55 85 base55_85 = true := by
  have h : (initialOK (boxAt 55 85) (cachedGrid 55 85) base55_85 &&
      basicTree 55 85 base55_85) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_85 : Prepared 55 85 := Or.inr ⟨base55_85,init55_85⟩
theorem prep55_86 : Prepared 55 86 := Or.inl (by decide +kernel)
theorem prep55_87 : Prepared 55 87 := Or.inl (by decide +kernel)
theorem prep55_88 : Prepared 55 88 := Or.inl (by decide +kernel)
theorem prep55_89 : Prepared 55 89 := Or.inl (by decide +kernel)
theorem prep55_90 : Prepared 55 90 := Or.inl (by decide +kernel)
theorem prep55_91 : Prepared 55 91 := Or.inl (by decide +kernel)
theorem prep55_92 : Prepared 55 92 := Or.inl (by decide +kernel)
theorem prep55_93 : Prepared 55 93 := Or.inl (by decide +kernel)
theorem prep55_94 : Prepared 55 94 := Or.inl (by decide +kernel)
theorem prep55_95 : Prepared 55 95 := Or.inl (by decide +kernel)

end Stage8Universal.D512
