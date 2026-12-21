import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_80 : Nat := baseWord 5 80
theorem init5_80 : initialOK (boxAt 5 80) (cachedGrid 5 80) base5_80 = true ∧
    basicTree 5 80 base5_80 = true := by
  have h : (initialOK (boxAt 5 80) (cachedGrid 5 80) base5_80 &&
      basicTree 5 80 base5_80) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_80 : Prepared 5 80 := Or.inr ⟨base5_80,init5_80⟩
def base5_81 : Nat := baseWord 5 81
theorem init5_81 : initialOK (boxAt 5 81) (cachedGrid 5 81) base5_81 = true ∧
    basicTree 5 81 base5_81 = true := by
  have h : (initialOK (boxAt 5 81) (cachedGrid 5 81) base5_81 &&
      basicTree 5 81 base5_81) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_81 : Prepared 5 81 := Or.inr ⟨base5_81,init5_81⟩
def base5_82 : Nat := baseWord 5 82
theorem init5_82 : initialOK (boxAt 5 82) (cachedGrid 5 82) base5_82 = true ∧
    basicTree 5 82 base5_82 = true := by
  have h : (initialOK (boxAt 5 82) (cachedGrid 5 82) base5_82 &&
      basicTree 5 82 base5_82) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_82 : Prepared 5 82 := Or.inr ⟨base5_82,init5_82⟩
def base5_83 : Nat := baseWord 5 83
theorem init5_83 : initialOK (boxAt 5 83) (cachedGrid 5 83) base5_83 = true ∧
    basicTree 5 83 base5_83 = true := by
  have h : (initialOK (boxAt 5 83) (cachedGrid 5 83) base5_83 &&
      basicTree 5 83 base5_83) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_83 : Prepared 5 83 := Or.inr ⟨base5_83,init5_83⟩
def base5_84 : Nat := baseWord 5 84
theorem init5_84 : initialOK (boxAt 5 84) (cachedGrid 5 84) base5_84 = true ∧
    basicTree 5 84 base5_84 = true := by
  have h : (initialOK (boxAt 5 84) (cachedGrid 5 84) base5_84 &&
      basicTree 5 84 base5_84) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_84 : Prepared 5 84 := Or.inr ⟨base5_84,init5_84⟩
def base5_85 : Nat := baseWord 5 85
theorem init5_85 : initialOK (boxAt 5 85) (cachedGrid 5 85) base5_85 = true ∧
    basicTree 5 85 base5_85 = true := by
  have h : (initialOK (boxAt 5 85) (cachedGrid 5 85) base5_85 &&
      basicTree 5 85 base5_85) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_85 : Prepared 5 85 := Or.inr ⟨base5_85,init5_85⟩
def base5_86 : Nat := baseWord 5 86
theorem init5_86 : initialOK (boxAt 5 86) (cachedGrid 5 86) base5_86 = true ∧
    basicTree 5 86 base5_86 = true := by
  have h : (initialOK (boxAt 5 86) (cachedGrid 5 86) base5_86 &&
      basicTree 5 86 base5_86) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_86 : Prepared 5 86 := Or.inr ⟨base5_86,init5_86⟩
def base5_87 : Nat := baseWord 5 87
theorem init5_87 : initialOK (boxAt 5 87) (cachedGrid 5 87) base5_87 = true ∧
    basicTree 5 87 base5_87 = true := by
  have h : (initialOK (boxAt 5 87) (cachedGrid 5 87) base5_87 &&
      basicTree 5 87 base5_87) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_87 : Prepared 5 87 := Or.inr ⟨base5_87,init5_87⟩
def base5_88 : Nat := baseWord 5 88
theorem init5_88 : initialOK (boxAt 5 88) (cachedGrid 5 88) base5_88 = true ∧
    basicTree 5 88 base5_88 = true := by
  have h : (initialOK (boxAt 5 88) (cachedGrid 5 88) base5_88 &&
      basicTree 5 88 base5_88) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_88 : Prepared 5 88 := Or.inr ⟨base5_88,init5_88⟩
def base5_89 : Nat := baseWord 5 89
theorem init5_89 : initialOK (boxAt 5 89) (cachedGrid 5 89) base5_89 = true ∧
    basicTree 5 89 base5_89 = true := by
  have h : (initialOK (boxAt 5 89) (cachedGrid 5 89) base5_89 &&
      basicTree 5 89 base5_89) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_89 : Prepared 5 89 := Or.inr ⟨base5_89,init5_89⟩
def base5_90 : Nat := baseWord 5 90
theorem init5_90 : initialOK (boxAt 5 90) (cachedGrid 5 90) base5_90 = true ∧
    basicTree 5 90 base5_90 = true := by
  have h : (initialOK (boxAt 5 90) (cachedGrid 5 90) base5_90 &&
      basicTree 5 90 base5_90) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_90 : Prepared 5 90 := Or.inr ⟨base5_90,init5_90⟩
def base5_91 : Nat := baseWord 5 91
theorem init5_91 : initialOK (boxAt 5 91) (cachedGrid 5 91) base5_91 = true ∧
    basicTree 5 91 base5_91 = true := by
  have h : (initialOK (boxAt 5 91) (cachedGrid 5 91) base5_91 &&
      basicTree 5 91 base5_91) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_91 : Prepared 5 91 := Or.inr ⟨base5_91,init5_91⟩
def base5_92 : Nat := baseWord 5 92
theorem init5_92 : initialOK (boxAt 5 92) (cachedGrid 5 92) base5_92 = true ∧
    basicTree 5 92 base5_92 = true := by
  have h : (initialOK (boxAt 5 92) (cachedGrid 5 92) base5_92 &&
      basicTree 5 92 base5_92) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_92 : Prepared 5 92 := Or.inr ⟨base5_92,init5_92⟩
def base5_93 : Nat := baseWord 5 93
theorem init5_93 : initialOK (boxAt 5 93) (cachedGrid 5 93) base5_93 = true ∧
    basicTree 5 93 base5_93 = true := by
  have h : (initialOK (boxAt 5 93) (cachedGrid 5 93) base5_93 &&
      basicTree 5 93 base5_93) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_93 : Prepared 5 93 := Or.inr ⟨base5_93,init5_93⟩
def base5_94 : Nat := baseWord 5 94
theorem init5_94 : initialOK (boxAt 5 94) (cachedGrid 5 94) base5_94 = true ∧
    basicTree 5 94 base5_94 = true := by
  have h : (initialOK (boxAt 5 94) (cachedGrid 5 94) base5_94 &&
      basicTree 5 94 base5_94) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_94 : Prepared 5 94 := Or.inr ⟨base5_94,init5_94⟩
def base5_95 : Nat := baseWord 5 95
theorem init5_95 : initialOK (boxAt 5 95) (cachedGrid 5 95) base5_95 = true ∧
    basicTree 5 95 base5_95 = true := by
  have h : (initialOK (boxAt 5 95) (cachedGrid 5 95) base5_95 &&
      basicTree 5 95 base5_95) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_95 : Prepared 5 95 := Or.inr ⟨base5_95,init5_95⟩

end Stage8Universal.D512
