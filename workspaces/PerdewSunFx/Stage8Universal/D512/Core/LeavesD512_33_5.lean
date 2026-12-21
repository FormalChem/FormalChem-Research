import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base33_80 : Nat := baseWord 33 80
theorem init33_80 : initialOK (boxAt 33 80) (cachedGrid 33 80) base33_80 = true ∧
    basicTree 33 80 base33_80 = true := by
  have h : (initialOK (boxAt 33 80) (cachedGrid 33 80) base33_80 &&
      basicTree 33 80 base33_80) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_80 : Prepared 33 80 := Or.inr ⟨base33_80,init33_80⟩
def base33_81 : Nat := baseWord 33 81
theorem init33_81 : initialOK (boxAt 33 81) (cachedGrid 33 81) base33_81 = true ∧
    basicTree 33 81 base33_81 = true := by
  have h : (initialOK (boxAt 33 81) (cachedGrid 33 81) base33_81 &&
      basicTree 33 81 base33_81) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_81 : Prepared 33 81 := Or.inr ⟨base33_81,init33_81⟩
def base33_82 : Nat := baseWord 33 82
theorem init33_82 : initialOK (boxAt 33 82) (cachedGrid 33 82) base33_82 = true ∧
    basicTree 33 82 base33_82 = true := by
  have h : (initialOK (boxAt 33 82) (cachedGrid 33 82) base33_82 &&
      basicTree 33 82 base33_82) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_82 : Prepared 33 82 := Or.inr ⟨base33_82,init33_82⟩
def base33_83 : Nat := baseWord 33 83
theorem init33_83 : initialOK (boxAt 33 83) (cachedGrid 33 83) base33_83 = true ∧
    basicTree 33 83 base33_83 = true := by
  have h : (initialOK (boxAt 33 83) (cachedGrid 33 83) base33_83 &&
      basicTree 33 83 base33_83) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_83 : Prepared 33 83 := Or.inr ⟨base33_83,init33_83⟩
def base33_84 : Nat := baseWord 33 84
theorem init33_84 : initialOK (boxAt 33 84) (cachedGrid 33 84) base33_84 = true ∧
    basicTree 33 84 base33_84 = true := by
  have h : (initialOK (boxAt 33 84) (cachedGrid 33 84) base33_84 &&
      basicTree 33 84 base33_84) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_84 : Prepared 33 84 := Or.inr ⟨base33_84,init33_84⟩
def base33_85 : Nat := baseWord 33 85
theorem init33_85 : initialOK (boxAt 33 85) (cachedGrid 33 85) base33_85 = true ∧
    basicTree 33 85 base33_85 = true := by
  have h : (initialOK (boxAt 33 85) (cachedGrid 33 85) base33_85 &&
      basicTree 33 85 base33_85) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_85 : Prepared 33 85 := Or.inr ⟨base33_85,init33_85⟩
def base33_86 : Nat := baseWord 33 86
theorem init33_86 : initialOK (boxAt 33 86) (cachedGrid 33 86) base33_86 = true ∧
    basicTree 33 86 base33_86 = true := by
  have h : (initialOK (boxAt 33 86) (cachedGrid 33 86) base33_86 &&
      basicTree 33 86 base33_86) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_86 : Prepared 33 86 := Or.inr ⟨base33_86,init33_86⟩
def base33_87 : Nat := baseWord 33 87
theorem init33_87 : initialOK (boxAt 33 87) (cachedGrid 33 87) base33_87 = true ∧
    basicTree 33 87 base33_87 = true := by
  have h : (initialOK (boxAt 33 87) (cachedGrid 33 87) base33_87 &&
      basicTree 33 87 base33_87) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_87 : Prepared 33 87 := Or.inr ⟨base33_87,init33_87⟩
def base33_88 : Nat := baseWord 33 88
theorem init33_88 : initialOK (boxAt 33 88) (cachedGrid 33 88) base33_88 = true ∧
    basicTree 33 88 base33_88 = true := by
  have h : (initialOK (boxAt 33 88) (cachedGrid 33 88) base33_88 &&
      basicTree 33 88 base33_88) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_88 : Prepared 33 88 := Or.inr ⟨base33_88,init33_88⟩
def base33_89 : Nat := baseWord 33 89
theorem init33_89 : initialOK (boxAt 33 89) (cachedGrid 33 89) base33_89 = true ∧
    basicTree 33 89 base33_89 = true := by
  have h : (initialOK (boxAt 33 89) (cachedGrid 33 89) base33_89 &&
      basicTree 33 89 base33_89) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_89 : Prepared 33 89 := Or.inr ⟨base33_89,init33_89⟩
def base33_90 : Nat := baseWord 33 90
theorem init33_90 : initialOK (boxAt 33 90) (cachedGrid 33 90) base33_90 = true ∧
    basicTree 33 90 base33_90 = true := by
  have h : (initialOK (boxAt 33 90) (cachedGrid 33 90) base33_90 &&
      basicTree 33 90 base33_90) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_90 : Prepared 33 90 := Or.inr ⟨base33_90,init33_90⟩
def base33_91 : Nat := baseWord 33 91
theorem init33_91 : initialOK (boxAt 33 91) (cachedGrid 33 91) base33_91 = true ∧
    basicTree 33 91 base33_91 = true := by
  have h : (initialOK (boxAt 33 91) (cachedGrid 33 91) base33_91 &&
      basicTree 33 91 base33_91) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_91 : Prepared 33 91 := Or.inr ⟨base33_91,init33_91⟩
def base33_92 : Nat := baseWord 33 92
theorem init33_92 : initialOK (boxAt 33 92) (cachedGrid 33 92) base33_92 = true ∧
    basicTree 33 92 base33_92 = true := by
  have h : (initialOK (boxAt 33 92) (cachedGrid 33 92) base33_92 &&
      basicTree 33 92 base33_92) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_92 : Prepared 33 92 := Or.inr ⟨base33_92,init33_92⟩
def base33_93 : Nat := baseWord 33 93
theorem init33_93 : initialOK (boxAt 33 93) (cachedGrid 33 93) base33_93 = true ∧
    basicTree 33 93 base33_93 = true := by
  have h : (initialOK (boxAt 33 93) (cachedGrid 33 93) base33_93 &&
      basicTree 33 93 base33_93) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_93 : Prepared 33 93 := Or.inr ⟨base33_93,init33_93⟩
def base33_94 : Nat := baseWord 33 94
theorem init33_94 : initialOK (boxAt 33 94) (cachedGrid 33 94) base33_94 = true ∧
    basicTree 33 94 base33_94 = true := by
  have h : (initialOK (boxAt 33 94) (cachedGrid 33 94) base33_94 &&
      basicTree 33 94 base33_94) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_94 : Prepared 33 94 := Or.inr ⟨base33_94,init33_94⟩
def base33_95 : Nat := baseWord 33 95
theorem init33_95 : initialOK (boxAt 33 95) (cachedGrid 33 95) base33_95 = true ∧
    basicTree 33 95 base33_95 = true := by
  have h : (initialOK (boxAt 33 95) (cachedGrid 33 95) base33_95 &&
      basicTree 33 95 base33_95) = true := by
    rw [basicTree, treeAt_row 33 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep33_95 : Prepared 33 95 := Or.inr ⟨base33_95,init33_95⟩

end Stage8Universal.D512
