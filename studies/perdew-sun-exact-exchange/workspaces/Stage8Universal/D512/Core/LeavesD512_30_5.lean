import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base30_80 : Nat := baseWord 30 80
theorem init30_80 : initialOK (boxAt 30 80) (cachedGrid 30 80) base30_80 = true ∧
    basicTree 30 80 base30_80 = true := by
  have h : (initialOK (boxAt 30 80) (cachedGrid 30 80) base30_80 &&
      basicTree 30 80 base30_80) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_80 : Prepared 30 80 := Or.inr ⟨base30_80,init30_80⟩
def base30_81 : Nat := baseWord 30 81
theorem init30_81 : initialOK (boxAt 30 81) (cachedGrid 30 81) base30_81 = true ∧
    basicTree 30 81 base30_81 = true := by
  have h : (initialOK (boxAt 30 81) (cachedGrid 30 81) base30_81 &&
      basicTree 30 81 base30_81) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_81 : Prepared 30 81 := Or.inr ⟨base30_81,init30_81⟩
def base30_82 : Nat := baseWord 30 82
theorem init30_82 : initialOK (boxAt 30 82) (cachedGrid 30 82) base30_82 = true ∧
    basicTree 30 82 base30_82 = true := by
  have h : (initialOK (boxAt 30 82) (cachedGrid 30 82) base30_82 &&
      basicTree 30 82 base30_82) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_82 : Prepared 30 82 := Or.inr ⟨base30_82,init30_82⟩
def base30_83 : Nat := baseWord 30 83
theorem init30_83 : initialOK (boxAt 30 83) (cachedGrid 30 83) base30_83 = true ∧
    basicTree 30 83 base30_83 = true := by
  have h : (initialOK (boxAt 30 83) (cachedGrid 30 83) base30_83 &&
      basicTree 30 83 base30_83) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_83 : Prepared 30 83 := Or.inr ⟨base30_83,init30_83⟩
def base30_84 : Nat := baseWord 30 84
theorem init30_84 : initialOK (boxAt 30 84) (cachedGrid 30 84) base30_84 = true ∧
    basicTree 30 84 base30_84 = true := by
  have h : (initialOK (boxAt 30 84) (cachedGrid 30 84) base30_84 &&
      basicTree 30 84 base30_84) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_84 : Prepared 30 84 := Or.inr ⟨base30_84,init30_84⟩
def base30_85 : Nat := baseWord 30 85
theorem init30_85 : initialOK (boxAt 30 85) (cachedGrid 30 85) base30_85 = true ∧
    basicTree 30 85 base30_85 = true := by
  have h : (initialOK (boxAt 30 85) (cachedGrid 30 85) base30_85 &&
      basicTree 30 85 base30_85) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_85 : Prepared 30 85 := Or.inr ⟨base30_85,init30_85⟩
def base30_86 : Nat := baseWord 30 86
theorem init30_86 : initialOK (boxAt 30 86) (cachedGrid 30 86) base30_86 = true ∧
    basicTree 30 86 base30_86 = true := by
  have h : (initialOK (boxAt 30 86) (cachedGrid 30 86) base30_86 &&
      basicTree 30 86 base30_86) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_86 : Prepared 30 86 := Or.inr ⟨base30_86,init30_86⟩
def base30_87 : Nat := baseWord 30 87
theorem init30_87 : initialOK (boxAt 30 87) (cachedGrid 30 87) base30_87 = true ∧
    basicTree 30 87 base30_87 = true := by
  have h : (initialOK (boxAt 30 87) (cachedGrid 30 87) base30_87 &&
      basicTree 30 87 base30_87) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_87 : Prepared 30 87 := Or.inr ⟨base30_87,init30_87⟩
def base30_88 : Nat := baseWord 30 88
theorem init30_88 : initialOK (boxAt 30 88) (cachedGrid 30 88) base30_88 = true ∧
    basicTree 30 88 base30_88 = true := by
  have h : (initialOK (boxAt 30 88) (cachedGrid 30 88) base30_88 &&
      basicTree 30 88 base30_88) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_88 : Prepared 30 88 := Or.inr ⟨base30_88,init30_88⟩
def base30_89 : Nat := baseWord 30 89
theorem init30_89 : initialOK (boxAt 30 89) (cachedGrid 30 89) base30_89 = true ∧
    basicTree 30 89 base30_89 = true := by
  have h : (initialOK (boxAt 30 89) (cachedGrid 30 89) base30_89 &&
      basicTree 30 89 base30_89) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_89 : Prepared 30 89 := Or.inr ⟨base30_89,init30_89⟩
def base30_90 : Nat := baseWord 30 90
theorem init30_90 : initialOK (boxAt 30 90) (cachedGrid 30 90) base30_90 = true ∧
    basicTree 30 90 base30_90 = true := by
  have h : (initialOK (boxAt 30 90) (cachedGrid 30 90) base30_90 &&
      basicTree 30 90 base30_90) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_90 : Prepared 30 90 := Or.inr ⟨base30_90,init30_90⟩
def base30_91 : Nat := baseWord 30 91
theorem init30_91 : initialOK (boxAt 30 91) (cachedGrid 30 91) base30_91 = true ∧
    basicTree 30 91 base30_91 = true := by
  have h : (initialOK (boxAt 30 91) (cachedGrid 30 91) base30_91 &&
      basicTree 30 91 base30_91) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_91 : Prepared 30 91 := Or.inr ⟨base30_91,init30_91⟩
def base30_92 : Nat := baseWord 30 92
theorem init30_92 : initialOK (boxAt 30 92) (cachedGrid 30 92) base30_92 = true ∧
    basicTree 30 92 base30_92 = true := by
  have h : (initialOK (boxAt 30 92) (cachedGrid 30 92) base30_92 &&
      basicTree 30 92 base30_92) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_92 : Prepared 30 92 := Or.inr ⟨base30_92,init30_92⟩
def base30_93 : Nat := baseWord 30 93
theorem init30_93 : initialOK (boxAt 30 93) (cachedGrid 30 93) base30_93 = true ∧
    basicTree 30 93 base30_93 = true := by
  have h : (initialOK (boxAt 30 93) (cachedGrid 30 93) base30_93 &&
      basicTree 30 93 base30_93) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_93 : Prepared 30 93 := Or.inr ⟨base30_93,init30_93⟩
def base30_94 : Nat := baseWord 30 94
theorem init30_94 : initialOK (boxAt 30 94) (cachedGrid 30 94) base30_94 = true ∧
    basicTree 30 94 base30_94 = true := by
  have h : (initialOK (boxAt 30 94) (cachedGrid 30 94) base30_94 &&
      basicTree 30 94 base30_94) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_94 : Prepared 30 94 := Or.inr ⟨base30_94,init30_94⟩
def base30_95 : Nat := baseWord 30 95
theorem init30_95 : initialOK (boxAt 30 95) (cachedGrid 30 95) base30_95 = true ∧
    basicTree 30 95 base30_95 = true := by
  have h : (initialOK (boxAt 30 95) (cachedGrid 30 95) base30_95 &&
      basicTree 30 95 base30_95) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_95 : Prepared 30 95 := Or.inr ⟨base30_95,init30_95⟩

end Stage8Universal.D512
