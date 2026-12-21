import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base39_80 : Nat := baseWord 39 80
theorem init39_80 : initialOK (boxAt 39 80) (cachedGrid 39 80) base39_80 = true ∧
    basicTree 39 80 base39_80 = true := by
  have h : (initialOK (boxAt 39 80) (cachedGrid 39 80) base39_80 &&
      basicTree 39 80 base39_80) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_80 : Prepared 39 80 := Or.inr ⟨base39_80,init39_80⟩
def base39_81 : Nat := baseWord 39 81
theorem init39_81 : initialOK (boxAt 39 81) (cachedGrid 39 81) base39_81 = true ∧
    basicTree 39 81 base39_81 = true := by
  have h : (initialOK (boxAt 39 81) (cachedGrid 39 81) base39_81 &&
      basicTree 39 81 base39_81) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_81 : Prepared 39 81 := Or.inr ⟨base39_81,init39_81⟩
def base39_82 : Nat := baseWord 39 82
theorem init39_82 : initialOK (boxAt 39 82) (cachedGrid 39 82) base39_82 = true ∧
    basicTree 39 82 base39_82 = true := by
  have h : (initialOK (boxAt 39 82) (cachedGrid 39 82) base39_82 &&
      basicTree 39 82 base39_82) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_82 : Prepared 39 82 := Or.inr ⟨base39_82,init39_82⟩
def base39_83 : Nat := baseWord 39 83
theorem init39_83 : initialOK (boxAt 39 83) (cachedGrid 39 83) base39_83 = true ∧
    basicTree 39 83 base39_83 = true := by
  have h : (initialOK (boxAt 39 83) (cachedGrid 39 83) base39_83 &&
      basicTree 39 83 base39_83) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_83 : Prepared 39 83 := Or.inr ⟨base39_83,init39_83⟩
def base39_84 : Nat := baseWord 39 84
theorem init39_84 : initialOK (boxAt 39 84) (cachedGrid 39 84) base39_84 = true ∧
    basicTree 39 84 base39_84 = true := by
  have h : (initialOK (boxAt 39 84) (cachedGrid 39 84) base39_84 &&
      basicTree 39 84 base39_84) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_84 : Prepared 39 84 := Or.inr ⟨base39_84,init39_84⟩
def base39_85 : Nat := baseWord 39 85
theorem init39_85 : initialOK (boxAt 39 85) (cachedGrid 39 85) base39_85 = true ∧
    basicTree 39 85 base39_85 = true := by
  have h : (initialOK (boxAt 39 85) (cachedGrid 39 85) base39_85 &&
      basicTree 39 85 base39_85) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_85 : Prepared 39 85 := Or.inr ⟨base39_85,init39_85⟩
def base39_86 : Nat := baseWord 39 86
theorem init39_86 : initialOK (boxAt 39 86) (cachedGrid 39 86) base39_86 = true ∧
    basicTree 39 86 base39_86 = true := by
  have h : (initialOK (boxAt 39 86) (cachedGrid 39 86) base39_86 &&
      basicTree 39 86 base39_86) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_86 : Prepared 39 86 := Or.inr ⟨base39_86,init39_86⟩
def base39_87 : Nat := baseWord 39 87
theorem init39_87 : initialOK (boxAt 39 87) (cachedGrid 39 87) base39_87 = true ∧
    basicTree 39 87 base39_87 = true := by
  have h : (initialOK (boxAt 39 87) (cachedGrid 39 87) base39_87 &&
      basicTree 39 87 base39_87) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_87 : Prepared 39 87 := Or.inr ⟨base39_87,init39_87⟩
def base39_88 : Nat := baseWord 39 88
theorem init39_88 : initialOK (boxAt 39 88) (cachedGrid 39 88) base39_88 = true ∧
    basicTree 39 88 base39_88 = true := by
  have h : (initialOK (boxAt 39 88) (cachedGrid 39 88) base39_88 &&
      basicTree 39 88 base39_88) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_88 : Prepared 39 88 := Or.inr ⟨base39_88,init39_88⟩
def base39_89 : Nat := baseWord 39 89
theorem init39_89 : initialOK (boxAt 39 89) (cachedGrid 39 89) base39_89 = true ∧
    basicTree 39 89 base39_89 = true := by
  have h : (initialOK (boxAt 39 89) (cachedGrid 39 89) base39_89 &&
      basicTree 39 89 base39_89) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_89 : Prepared 39 89 := Or.inr ⟨base39_89,init39_89⟩
def base39_90 : Nat := baseWord 39 90
theorem init39_90 : initialOK (boxAt 39 90) (cachedGrid 39 90) base39_90 = true ∧
    basicTree 39 90 base39_90 = true := by
  have h : (initialOK (boxAt 39 90) (cachedGrid 39 90) base39_90 &&
      basicTree 39 90 base39_90) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_90 : Prepared 39 90 := Or.inr ⟨base39_90,init39_90⟩
def base39_91 : Nat := baseWord 39 91
theorem init39_91 : initialOK (boxAt 39 91) (cachedGrid 39 91) base39_91 = true ∧
    basicTree 39 91 base39_91 = true := by
  have h : (initialOK (boxAt 39 91) (cachedGrid 39 91) base39_91 &&
      basicTree 39 91 base39_91) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_91 : Prepared 39 91 := Or.inr ⟨base39_91,init39_91⟩
def base39_92 : Nat := baseWord 39 92
theorem init39_92 : initialOK (boxAt 39 92) (cachedGrid 39 92) base39_92 = true ∧
    basicTree 39 92 base39_92 = true := by
  have h : (initialOK (boxAt 39 92) (cachedGrid 39 92) base39_92 &&
      basicTree 39 92 base39_92) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_92 : Prepared 39 92 := Or.inr ⟨base39_92,init39_92⟩
def base39_93 : Nat := baseWord 39 93
theorem init39_93 : initialOK (boxAt 39 93) (cachedGrid 39 93) base39_93 = true ∧
    basicTree 39 93 base39_93 = true := by
  have h : (initialOK (boxAt 39 93) (cachedGrid 39 93) base39_93 &&
      basicTree 39 93 base39_93) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_93 : Prepared 39 93 := Or.inr ⟨base39_93,init39_93⟩
def base39_94 : Nat := baseWord 39 94
theorem init39_94 : initialOK (boxAt 39 94) (cachedGrid 39 94) base39_94 = true ∧
    basicTree 39 94 base39_94 = true := by
  have h : (initialOK (boxAt 39 94) (cachedGrid 39 94) base39_94 &&
      basicTree 39 94 base39_94) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_94 : Prepared 39 94 := Or.inr ⟨base39_94,init39_94⟩
def base39_95 : Nat := baseWord 39 95
theorem init39_95 : initialOK (boxAt 39 95) (cachedGrid 39 95) base39_95 = true ∧
    basicTree 39 95 base39_95 = true := by
  have h : (initialOK (boxAt 39 95) (cachedGrid 39 95) base39_95 &&
      basicTree 39 95 base39_95) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_95 : Prepared 39 95 := Or.inr ⟨base39_95,init39_95⟩

end Stage8Universal.D512
