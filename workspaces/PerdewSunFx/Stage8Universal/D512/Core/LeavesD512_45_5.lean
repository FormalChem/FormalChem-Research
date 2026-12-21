import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base45_80 : Nat := baseWord 45 80
theorem init45_80 : initialOK (boxAt 45 80) (cachedGrid 45 80) base45_80 = true ∧
    basicTree 45 80 base45_80 = true := by
  have h : (initialOK (boxAt 45 80) (cachedGrid 45 80) base45_80 &&
      basicTree 45 80 base45_80) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_80 : Prepared 45 80 := Or.inr ⟨base45_80,init45_80⟩
def base45_81 : Nat := baseWord 45 81
theorem init45_81 : initialOK (boxAt 45 81) (cachedGrid 45 81) base45_81 = true ∧
    basicTree 45 81 base45_81 = true := by
  have h : (initialOK (boxAt 45 81) (cachedGrid 45 81) base45_81 &&
      basicTree 45 81 base45_81) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_81 : Prepared 45 81 := Or.inr ⟨base45_81,init45_81⟩
def base45_82 : Nat := baseWord 45 82
theorem init45_82 : initialOK (boxAt 45 82) (cachedGrid 45 82) base45_82 = true ∧
    basicTree 45 82 base45_82 = true := by
  have h : (initialOK (boxAt 45 82) (cachedGrid 45 82) base45_82 &&
      basicTree 45 82 base45_82) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_82 : Prepared 45 82 := Or.inr ⟨base45_82,init45_82⟩
def base45_83 : Nat := baseWord 45 83
theorem init45_83 : initialOK (boxAt 45 83) (cachedGrid 45 83) base45_83 = true ∧
    basicTree 45 83 base45_83 = true := by
  have h : (initialOK (boxAt 45 83) (cachedGrid 45 83) base45_83 &&
      basicTree 45 83 base45_83) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_83 : Prepared 45 83 := Or.inr ⟨base45_83,init45_83⟩
def base45_84 : Nat := baseWord 45 84
theorem init45_84 : initialOK (boxAt 45 84) (cachedGrid 45 84) base45_84 = true ∧
    basicTree 45 84 base45_84 = true := by
  have h : (initialOK (boxAt 45 84) (cachedGrid 45 84) base45_84 &&
      basicTree 45 84 base45_84) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_84 : Prepared 45 84 := Or.inr ⟨base45_84,init45_84⟩
def base45_85 : Nat := baseWord 45 85
theorem init45_85 : initialOK (boxAt 45 85) (cachedGrid 45 85) base45_85 = true ∧
    basicTree 45 85 base45_85 = true := by
  have h : (initialOK (boxAt 45 85) (cachedGrid 45 85) base45_85 &&
      basicTree 45 85 base45_85) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_85 : Prepared 45 85 := Or.inr ⟨base45_85,init45_85⟩
def base45_86 : Nat := baseWord 45 86
theorem init45_86 : initialOK (boxAt 45 86) (cachedGrid 45 86) base45_86 = true ∧
    basicTree 45 86 base45_86 = true := by
  have h : (initialOK (boxAt 45 86) (cachedGrid 45 86) base45_86 &&
      basicTree 45 86 base45_86) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_86 : Prepared 45 86 := Or.inr ⟨base45_86,init45_86⟩
def base45_87 : Nat := baseWord 45 87
theorem init45_87 : initialOK (boxAt 45 87) (cachedGrid 45 87) base45_87 = true ∧
    basicTree 45 87 base45_87 = true := by
  have h : (initialOK (boxAt 45 87) (cachedGrid 45 87) base45_87 &&
      basicTree 45 87 base45_87) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_87 : Prepared 45 87 := Or.inr ⟨base45_87,init45_87⟩
def base45_88 : Nat := baseWord 45 88
theorem init45_88 : initialOK (boxAt 45 88) (cachedGrid 45 88) base45_88 = true ∧
    basicTree 45 88 base45_88 = true := by
  have h : (initialOK (boxAt 45 88) (cachedGrid 45 88) base45_88 &&
      basicTree 45 88 base45_88) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_88 : Prepared 45 88 := Or.inr ⟨base45_88,init45_88⟩
def base45_89 : Nat := baseWord 45 89
theorem init45_89 : initialOK (boxAt 45 89) (cachedGrid 45 89) base45_89 = true ∧
    basicTree 45 89 base45_89 = true := by
  have h : (initialOK (boxAt 45 89) (cachedGrid 45 89) base45_89 &&
      basicTree 45 89 base45_89) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_89 : Prepared 45 89 := Or.inr ⟨base45_89,init45_89⟩
def base45_90 : Nat := baseWord 45 90
theorem init45_90 : initialOK (boxAt 45 90) (cachedGrid 45 90) base45_90 = true ∧
    basicTree 45 90 base45_90 = true := by
  have h : (initialOK (boxAt 45 90) (cachedGrid 45 90) base45_90 &&
      basicTree 45 90 base45_90) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_90 : Prepared 45 90 := Or.inr ⟨base45_90,init45_90⟩
def base45_91 : Nat := baseWord 45 91
theorem init45_91 : initialOK (boxAt 45 91) (cachedGrid 45 91) base45_91 = true ∧
    basicTree 45 91 base45_91 = true := by
  have h : (initialOK (boxAt 45 91) (cachedGrid 45 91) base45_91 &&
      basicTree 45 91 base45_91) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_91 : Prepared 45 91 := Or.inr ⟨base45_91,init45_91⟩
def base45_92 : Nat := baseWord 45 92
theorem init45_92 : initialOK (boxAt 45 92) (cachedGrid 45 92) base45_92 = true ∧
    basicTree 45 92 base45_92 = true := by
  have h : (initialOK (boxAt 45 92) (cachedGrid 45 92) base45_92 &&
      basicTree 45 92 base45_92) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_92 : Prepared 45 92 := Or.inr ⟨base45_92,init45_92⟩
def base45_93 : Nat := baseWord 45 93
theorem init45_93 : initialOK (boxAt 45 93) (cachedGrid 45 93) base45_93 = true ∧
    basicTree 45 93 base45_93 = true := by
  have h : (initialOK (boxAt 45 93) (cachedGrid 45 93) base45_93 &&
      basicTree 45 93 base45_93) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_93 : Prepared 45 93 := Or.inr ⟨base45_93,init45_93⟩
def base45_94 : Nat := baseWord 45 94
theorem init45_94 : initialOK (boxAt 45 94) (cachedGrid 45 94) base45_94 = true ∧
    basicTree 45 94 base45_94 = true := by
  have h : (initialOK (boxAt 45 94) (cachedGrid 45 94) base45_94 &&
      basicTree 45 94 base45_94) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_94 : Prepared 45 94 := Or.inr ⟨base45_94,init45_94⟩
def base45_95 : Nat := baseWord 45 95
theorem init45_95 : initialOK (boxAt 45 95) (cachedGrid 45 95) base45_95 = true ∧
    basicTree 45 95 base45_95 = true := by
  have h : (initialOK (boxAt 45 95) (cachedGrid 45 95) base45_95 &&
      basicTree 45 95 base45_95) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_95 : Prepared 45 95 := Or.inr ⟨base45_95,init45_95⟩

end Stage8Universal.D512
