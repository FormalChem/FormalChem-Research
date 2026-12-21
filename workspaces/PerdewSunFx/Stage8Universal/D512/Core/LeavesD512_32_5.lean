import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base32_80 : Nat := baseWord 32 80
theorem init32_80 : initialOK (boxAt 32 80) (cachedGrid 32 80) base32_80 = true ∧
    basicTree 32 80 base32_80 = true := by
  have h : (initialOK (boxAt 32 80) (cachedGrid 32 80) base32_80 &&
      basicTree 32 80 base32_80) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_80 : Prepared 32 80 := Or.inr ⟨base32_80,init32_80⟩
def base32_81 : Nat := baseWord 32 81
theorem init32_81 : initialOK (boxAt 32 81) (cachedGrid 32 81) base32_81 = true ∧
    basicTree 32 81 base32_81 = true := by
  have h : (initialOK (boxAt 32 81) (cachedGrid 32 81) base32_81 &&
      basicTree 32 81 base32_81) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_81 : Prepared 32 81 := Or.inr ⟨base32_81,init32_81⟩
def base32_82 : Nat := baseWord 32 82
theorem init32_82 : initialOK (boxAt 32 82) (cachedGrid 32 82) base32_82 = true ∧
    basicTree 32 82 base32_82 = true := by
  have h : (initialOK (boxAt 32 82) (cachedGrid 32 82) base32_82 &&
      basicTree 32 82 base32_82) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_82 : Prepared 32 82 := Or.inr ⟨base32_82,init32_82⟩
def base32_83 : Nat := baseWord 32 83
theorem init32_83 : initialOK (boxAt 32 83) (cachedGrid 32 83) base32_83 = true ∧
    basicTree 32 83 base32_83 = true := by
  have h : (initialOK (boxAt 32 83) (cachedGrid 32 83) base32_83 &&
      basicTree 32 83 base32_83) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_83 : Prepared 32 83 := Or.inr ⟨base32_83,init32_83⟩
def base32_84 : Nat := baseWord 32 84
theorem init32_84 : initialOK (boxAt 32 84) (cachedGrid 32 84) base32_84 = true ∧
    basicTree 32 84 base32_84 = true := by
  have h : (initialOK (boxAt 32 84) (cachedGrid 32 84) base32_84 &&
      basicTree 32 84 base32_84) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_84 : Prepared 32 84 := Or.inr ⟨base32_84,init32_84⟩
def base32_85 : Nat := baseWord 32 85
theorem init32_85 : initialOK (boxAt 32 85) (cachedGrid 32 85) base32_85 = true ∧
    basicTree 32 85 base32_85 = true := by
  have h : (initialOK (boxAt 32 85) (cachedGrid 32 85) base32_85 &&
      basicTree 32 85 base32_85) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_85 : Prepared 32 85 := Or.inr ⟨base32_85,init32_85⟩
def base32_86 : Nat := baseWord 32 86
theorem init32_86 : initialOK (boxAt 32 86) (cachedGrid 32 86) base32_86 = true ∧
    basicTree 32 86 base32_86 = true := by
  have h : (initialOK (boxAt 32 86) (cachedGrid 32 86) base32_86 &&
      basicTree 32 86 base32_86) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_86 : Prepared 32 86 := Or.inr ⟨base32_86,init32_86⟩
def base32_87 : Nat := baseWord 32 87
theorem init32_87 : initialOK (boxAt 32 87) (cachedGrid 32 87) base32_87 = true ∧
    basicTree 32 87 base32_87 = true := by
  have h : (initialOK (boxAt 32 87) (cachedGrid 32 87) base32_87 &&
      basicTree 32 87 base32_87) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_87 : Prepared 32 87 := Or.inr ⟨base32_87,init32_87⟩
def base32_88 : Nat := baseWord 32 88
theorem init32_88 : initialOK (boxAt 32 88) (cachedGrid 32 88) base32_88 = true ∧
    basicTree 32 88 base32_88 = true := by
  have h : (initialOK (boxAt 32 88) (cachedGrid 32 88) base32_88 &&
      basicTree 32 88 base32_88) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_88 : Prepared 32 88 := Or.inr ⟨base32_88,init32_88⟩
def base32_89 : Nat := baseWord 32 89
theorem init32_89 : initialOK (boxAt 32 89) (cachedGrid 32 89) base32_89 = true ∧
    basicTree 32 89 base32_89 = true := by
  have h : (initialOK (boxAt 32 89) (cachedGrid 32 89) base32_89 &&
      basicTree 32 89 base32_89) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_89 : Prepared 32 89 := Or.inr ⟨base32_89,init32_89⟩
def base32_90 : Nat := baseWord 32 90
theorem init32_90 : initialOK (boxAt 32 90) (cachedGrid 32 90) base32_90 = true ∧
    basicTree 32 90 base32_90 = true := by
  have h : (initialOK (boxAt 32 90) (cachedGrid 32 90) base32_90 &&
      basicTree 32 90 base32_90) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_90 : Prepared 32 90 := Or.inr ⟨base32_90,init32_90⟩
def base32_91 : Nat := baseWord 32 91
theorem init32_91 : initialOK (boxAt 32 91) (cachedGrid 32 91) base32_91 = true ∧
    basicTree 32 91 base32_91 = true := by
  have h : (initialOK (boxAt 32 91) (cachedGrid 32 91) base32_91 &&
      basicTree 32 91 base32_91) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_91 : Prepared 32 91 := Or.inr ⟨base32_91,init32_91⟩
def base32_92 : Nat := baseWord 32 92
theorem init32_92 : initialOK (boxAt 32 92) (cachedGrid 32 92) base32_92 = true ∧
    basicTree 32 92 base32_92 = true := by
  have h : (initialOK (boxAt 32 92) (cachedGrid 32 92) base32_92 &&
      basicTree 32 92 base32_92) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_92 : Prepared 32 92 := Or.inr ⟨base32_92,init32_92⟩
def base32_93 : Nat := baseWord 32 93
theorem init32_93 : initialOK (boxAt 32 93) (cachedGrid 32 93) base32_93 = true ∧
    basicTree 32 93 base32_93 = true := by
  have h : (initialOK (boxAt 32 93) (cachedGrid 32 93) base32_93 &&
      basicTree 32 93 base32_93) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_93 : Prepared 32 93 := Or.inr ⟨base32_93,init32_93⟩
def base32_94 : Nat := baseWord 32 94
theorem init32_94 : initialOK (boxAt 32 94) (cachedGrid 32 94) base32_94 = true ∧
    basicTree 32 94 base32_94 = true := by
  have h : (initialOK (boxAt 32 94) (cachedGrid 32 94) base32_94 &&
      basicTree 32 94 base32_94) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_94 : Prepared 32 94 := Or.inr ⟨base32_94,init32_94⟩
def base32_95 : Nat := baseWord 32 95
theorem init32_95 : initialOK (boxAt 32 95) (cachedGrid 32 95) base32_95 = true ∧
    basicTree 32 95 base32_95 = true := by
  have h : (initialOK (boxAt 32 95) (cachedGrid 32 95) base32_95 &&
      basicTree 32 95 base32_95) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_95 : Prepared 32 95 := Or.inr ⟨base32_95,init32_95⟩

end Stage8Universal.D512
