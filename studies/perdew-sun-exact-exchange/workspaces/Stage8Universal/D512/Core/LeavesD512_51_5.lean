import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base51_80 : Nat := baseWord 51 80
theorem init51_80 : initialOK (boxAt 51 80) (cachedGrid 51 80) base51_80 = true ∧
    basicTree 51 80 base51_80 = true := by
  have h : (initialOK (boxAt 51 80) (cachedGrid 51 80) base51_80 &&
      basicTree 51 80 base51_80) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_80 : Prepared 51 80 := Or.inr ⟨base51_80,init51_80⟩
def base51_81 : Nat := baseWord 51 81
theorem init51_81 : initialOK (boxAt 51 81) (cachedGrid 51 81) base51_81 = true ∧
    basicTree 51 81 base51_81 = true := by
  have h : (initialOK (boxAt 51 81) (cachedGrid 51 81) base51_81 &&
      basicTree 51 81 base51_81) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_81 : Prepared 51 81 := Or.inr ⟨base51_81,init51_81⟩
def base51_82 : Nat := baseWord 51 82
theorem init51_82 : initialOK (boxAt 51 82) (cachedGrid 51 82) base51_82 = true ∧
    basicTree 51 82 base51_82 = true := by
  have h : (initialOK (boxAt 51 82) (cachedGrid 51 82) base51_82 &&
      basicTree 51 82 base51_82) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_82 : Prepared 51 82 := Or.inr ⟨base51_82,init51_82⟩
def base51_83 : Nat := baseWord 51 83
theorem init51_83 : initialOK (boxAt 51 83) (cachedGrid 51 83) base51_83 = true ∧
    basicTree 51 83 base51_83 = true := by
  have h : (initialOK (boxAt 51 83) (cachedGrid 51 83) base51_83 &&
      basicTree 51 83 base51_83) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_83 : Prepared 51 83 := Or.inr ⟨base51_83,init51_83⟩
def base51_84 : Nat := baseWord 51 84
theorem init51_84 : initialOK (boxAt 51 84) (cachedGrid 51 84) base51_84 = true ∧
    basicTree 51 84 base51_84 = true := by
  have h : (initialOK (boxAt 51 84) (cachedGrid 51 84) base51_84 &&
      basicTree 51 84 base51_84) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_84 : Prepared 51 84 := Or.inr ⟨base51_84,init51_84⟩
def base51_85 : Nat := baseWord 51 85
theorem init51_85 : initialOK (boxAt 51 85) (cachedGrid 51 85) base51_85 = true ∧
    basicTree 51 85 base51_85 = true := by
  have h : (initialOK (boxAt 51 85) (cachedGrid 51 85) base51_85 &&
      basicTree 51 85 base51_85) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_85 : Prepared 51 85 := Or.inr ⟨base51_85,init51_85⟩
def base51_86 : Nat := baseWord 51 86
theorem init51_86 : initialOK (boxAt 51 86) (cachedGrid 51 86) base51_86 = true ∧
    basicTree 51 86 base51_86 = true := by
  have h : (initialOK (boxAt 51 86) (cachedGrid 51 86) base51_86 &&
      basicTree 51 86 base51_86) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_86 : Prepared 51 86 := Or.inr ⟨base51_86,init51_86⟩
def base51_87 : Nat := baseWord 51 87
theorem init51_87 : initialOK (boxAt 51 87) (cachedGrid 51 87) base51_87 = true ∧
    basicTree 51 87 base51_87 = true := by
  have h : (initialOK (boxAt 51 87) (cachedGrid 51 87) base51_87 &&
      basicTree 51 87 base51_87) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_87 : Prepared 51 87 := Or.inr ⟨base51_87,init51_87⟩
def base51_88 : Nat := baseWord 51 88
theorem init51_88 : initialOK (boxAt 51 88) (cachedGrid 51 88) base51_88 = true ∧
    basicTree 51 88 base51_88 = true := by
  have h : (initialOK (boxAt 51 88) (cachedGrid 51 88) base51_88 &&
      basicTree 51 88 base51_88) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_88 : Prepared 51 88 := Or.inr ⟨base51_88,init51_88⟩
def base51_89 : Nat := baseWord 51 89
theorem init51_89 : initialOK (boxAt 51 89) (cachedGrid 51 89) base51_89 = true ∧
    basicTree 51 89 base51_89 = true := by
  have h : (initialOK (boxAt 51 89) (cachedGrid 51 89) base51_89 &&
      basicTree 51 89 base51_89) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_89 : Prepared 51 89 := Or.inr ⟨base51_89,init51_89⟩
def base51_90 : Nat := baseWord 51 90
theorem init51_90 : initialOK (boxAt 51 90) (cachedGrid 51 90) base51_90 = true ∧
    basicTree 51 90 base51_90 = true := by
  have h : (initialOK (boxAt 51 90) (cachedGrid 51 90) base51_90 &&
      basicTree 51 90 base51_90) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_90 : Prepared 51 90 := Or.inr ⟨base51_90,init51_90⟩
def base51_91 : Nat := baseWord 51 91
theorem init51_91 : initialOK (boxAt 51 91) (cachedGrid 51 91) base51_91 = true ∧
    basicTree 51 91 base51_91 = true := by
  have h : (initialOK (boxAt 51 91) (cachedGrid 51 91) base51_91 &&
      basicTree 51 91 base51_91) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_91 : Prepared 51 91 := Or.inr ⟨base51_91,init51_91⟩
def base51_92 : Nat := baseWord 51 92
theorem init51_92 : initialOK (boxAt 51 92) (cachedGrid 51 92) base51_92 = true ∧
    basicTree 51 92 base51_92 = true := by
  have h : (initialOK (boxAt 51 92) (cachedGrid 51 92) base51_92 &&
      basicTree 51 92 base51_92) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_92 : Prepared 51 92 := Or.inr ⟨base51_92,init51_92⟩
def base51_93 : Nat := baseWord 51 93
theorem init51_93 : initialOK (boxAt 51 93) (cachedGrid 51 93) base51_93 = true ∧
    basicTree 51 93 base51_93 = true := by
  have h : (initialOK (boxAt 51 93) (cachedGrid 51 93) base51_93 &&
      basicTree 51 93 base51_93) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_93 : Prepared 51 93 := Or.inr ⟨base51_93,init51_93⟩
theorem prep51_94 : Prepared 51 94 := Or.inl (by decide +kernel)
theorem prep51_95 : Prepared 51 95 := Or.inl (by decide +kernel)

end Stage8Universal.D512
