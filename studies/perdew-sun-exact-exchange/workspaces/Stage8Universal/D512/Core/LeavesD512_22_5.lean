import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base22_80 : Nat := baseWord 22 80
theorem init22_80 : initialOK (boxAt 22 80) (cachedGrid 22 80) base22_80 = true ∧
    basicTree 22 80 base22_80 = true := by
  have h : (initialOK (boxAt 22 80) (cachedGrid 22 80) base22_80 &&
      basicTree 22 80 base22_80) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_80 : Prepared 22 80 := Or.inr ⟨base22_80,init22_80⟩
def base22_81 : Nat := baseWord 22 81
theorem init22_81 : initialOK (boxAt 22 81) (cachedGrid 22 81) base22_81 = true ∧
    basicTree 22 81 base22_81 = true := by
  have h : (initialOK (boxAt 22 81) (cachedGrid 22 81) base22_81 &&
      basicTree 22 81 base22_81) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_81 : Prepared 22 81 := Or.inr ⟨base22_81,init22_81⟩
def base22_82 : Nat := baseWord 22 82
theorem init22_82 : initialOK (boxAt 22 82) (cachedGrid 22 82) base22_82 = true ∧
    basicTree 22 82 base22_82 = true := by
  have h : (initialOK (boxAt 22 82) (cachedGrid 22 82) base22_82 &&
      basicTree 22 82 base22_82) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_82 : Prepared 22 82 := Or.inr ⟨base22_82,init22_82⟩
def base22_83 : Nat := baseWord 22 83
theorem init22_83 : initialOK (boxAt 22 83) (cachedGrid 22 83) base22_83 = true ∧
    basicTree 22 83 base22_83 = true := by
  have h : (initialOK (boxAt 22 83) (cachedGrid 22 83) base22_83 &&
      basicTree 22 83 base22_83) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_83 : Prepared 22 83 := Or.inr ⟨base22_83,init22_83⟩
def base22_84 : Nat := baseWord 22 84
theorem init22_84 : initialOK (boxAt 22 84) (cachedGrid 22 84) base22_84 = true ∧
    basicTree 22 84 base22_84 = true := by
  have h : (initialOK (boxAt 22 84) (cachedGrid 22 84) base22_84 &&
      basicTree 22 84 base22_84) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_84 : Prepared 22 84 := Or.inr ⟨base22_84,init22_84⟩
def base22_85 : Nat := baseWord 22 85
theorem init22_85 : initialOK (boxAt 22 85) (cachedGrid 22 85) base22_85 = true ∧
    basicTree 22 85 base22_85 = true := by
  have h : (initialOK (boxAt 22 85) (cachedGrid 22 85) base22_85 &&
      basicTree 22 85 base22_85) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_85 : Prepared 22 85 := Or.inr ⟨base22_85,init22_85⟩
def base22_86 : Nat := baseWord 22 86
theorem init22_86 : initialOK (boxAt 22 86) (cachedGrid 22 86) base22_86 = true ∧
    basicTree 22 86 base22_86 = true := by
  have h : (initialOK (boxAt 22 86) (cachedGrid 22 86) base22_86 &&
      basicTree 22 86 base22_86) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_86 : Prepared 22 86 := Or.inr ⟨base22_86,init22_86⟩
def base22_87 : Nat := baseWord 22 87
theorem init22_87 : initialOK (boxAt 22 87) (cachedGrid 22 87) base22_87 = true ∧
    basicTree 22 87 base22_87 = true := by
  have h : (initialOK (boxAt 22 87) (cachedGrid 22 87) base22_87 &&
      basicTree 22 87 base22_87) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_87 : Prepared 22 87 := Or.inr ⟨base22_87,init22_87⟩
def base22_88 : Nat := baseWord 22 88
theorem init22_88 : initialOK (boxAt 22 88) (cachedGrid 22 88) base22_88 = true ∧
    basicTree 22 88 base22_88 = true := by
  have h : (initialOK (boxAt 22 88) (cachedGrid 22 88) base22_88 &&
      basicTree 22 88 base22_88) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_88 : Prepared 22 88 := Or.inr ⟨base22_88,init22_88⟩
def base22_89 : Nat := baseWord 22 89
theorem init22_89 : initialOK (boxAt 22 89) (cachedGrid 22 89) base22_89 = true ∧
    basicTree 22 89 base22_89 = true := by
  have h : (initialOK (boxAt 22 89) (cachedGrid 22 89) base22_89 &&
      basicTree 22 89 base22_89) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_89 : Prepared 22 89 := Or.inr ⟨base22_89,init22_89⟩
def base22_90 : Nat := baseWord 22 90
theorem init22_90 : initialOK (boxAt 22 90) (cachedGrid 22 90) base22_90 = true ∧
    basicTree 22 90 base22_90 = true := by
  have h : (initialOK (boxAt 22 90) (cachedGrid 22 90) base22_90 &&
      basicTree 22 90 base22_90) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_90 : Prepared 22 90 := Or.inr ⟨base22_90,init22_90⟩
def base22_91 : Nat := baseWord 22 91
theorem init22_91 : initialOK (boxAt 22 91) (cachedGrid 22 91) base22_91 = true ∧
    basicTree 22 91 base22_91 = true := by
  have h : (initialOK (boxAt 22 91) (cachedGrid 22 91) base22_91 &&
      basicTree 22 91 base22_91) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_91 : Prepared 22 91 := Or.inr ⟨base22_91,init22_91⟩
def base22_92 : Nat := baseWord 22 92
theorem init22_92 : initialOK (boxAt 22 92) (cachedGrid 22 92) base22_92 = true ∧
    basicTree 22 92 base22_92 = true := by
  have h : (initialOK (boxAt 22 92) (cachedGrid 22 92) base22_92 &&
      basicTree 22 92 base22_92) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_92 : Prepared 22 92 := Or.inr ⟨base22_92,init22_92⟩
def base22_93 : Nat := baseWord 22 93
theorem init22_93 : initialOK (boxAt 22 93) (cachedGrid 22 93) base22_93 = true ∧
    basicTree 22 93 base22_93 = true := by
  have h : (initialOK (boxAt 22 93) (cachedGrid 22 93) base22_93 &&
      basicTree 22 93 base22_93) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_93 : Prepared 22 93 := Or.inr ⟨base22_93,init22_93⟩
def base22_94 : Nat := baseWord 22 94
theorem init22_94 : initialOK (boxAt 22 94) (cachedGrid 22 94) base22_94 = true ∧
    basicTree 22 94 base22_94 = true := by
  have h : (initialOK (boxAt 22 94) (cachedGrid 22 94) base22_94 &&
      basicTree 22 94 base22_94) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_94 : Prepared 22 94 := Or.inr ⟨base22_94,init22_94⟩
def base22_95 : Nat := baseWord 22 95
theorem init22_95 : initialOK (boxAt 22 95) (cachedGrid 22 95) base22_95 = true ∧
    basicTree 22 95 base22_95 = true := by
  have h : (initialOK (boxAt 22 95) (cachedGrid 22 95) base22_95 &&
      basicTree 22 95 base22_95) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_95 : Prepared 22 95 := Or.inr ⟨base22_95,init22_95⟩

end Stage8Universal.D512
