import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base36_80 : Nat := baseWord 36 80
theorem init36_80 : initialOK (boxAt 36 80) (cachedGrid 36 80) base36_80 = true ∧
    basicTree 36 80 base36_80 = true := by
  have h : (initialOK (boxAt 36 80) (cachedGrid 36 80) base36_80 &&
      basicTree 36 80 base36_80) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_80 : Prepared 36 80 := Or.inr ⟨base36_80,init36_80⟩
def base36_81 : Nat := baseWord 36 81
theorem init36_81 : initialOK (boxAt 36 81) (cachedGrid 36 81) base36_81 = true ∧
    basicTree 36 81 base36_81 = true := by
  have h : (initialOK (boxAt 36 81) (cachedGrid 36 81) base36_81 &&
      basicTree 36 81 base36_81) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_81 : Prepared 36 81 := Or.inr ⟨base36_81,init36_81⟩
def base36_82 : Nat := baseWord 36 82
theorem init36_82 : initialOK (boxAt 36 82) (cachedGrid 36 82) base36_82 = true ∧
    basicTree 36 82 base36_82 = true := by
  have h : (initialOK (boxAt 36 82) (cachedGrid 36 82) base36_82 &&
      basicTree 36 82 base36_82) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_82 : Prepared 36 82 := Or.inr ⟨base36_82,init36_82⟩
def base36_83 : Nat := baseWord 36 83
theorem init36_83 : initialOK (boxAt 36 83) (cachedGrid 36 83) base36_83 = true ∧
    basicTree 36 83 base36_83 = true := by
  have h : (initialOK (boxAt 36 83) (cachedGrid 36 83) base36_83 &&
      basicTree 36 83 base36_83) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_83 : Prepared 36 83 := Or.inr ⟨base36_83,init36_83⟩
def base36_84 : Nat := baseWord 36 84
theorem init36_84 : initialOK (boxAt 36 84) (cachedGrid 36 84) base36_84 = true ∧
    basicTree 36 84 base36_84 = true := by
  have h : (initialOK (boxAt 36 84) (cachedGrid 36 84) base36_84 &&
      basicTree 36 84 base36_84) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_84 : Prepared 36 84 := Or.inr ⟨base36_84,init36_84⟩
def base36_85 : Nat := baseWord 36 85
theorem init36_85 : initialOK (boxAt 36 85) (cachedGrid 36 85) base36_85 = true ∧
    basicTree 36 85 base36_85 = true := by
  have h : (initialOK (boxAt 36 85) (cachedGrid 36 85) base36_85 &&
      basicTree 36 85 base36_85) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_85 : Prepared 36 85 := Or.inr ⟨base36_85,init36_85⟩
def base36_86 : Nat := baseWord 36 86
theorem init36_86 : initialOK (boxAt 36 86) (cachedGrid 36 86) base36_86 = true ∧
    basicTree 36 86 base36_86 = true := by
  have h : (initialOK (boxAt 36 86) (cachedGrid 36 86) base36_86 &&
      basicTree 36 86 base36_86) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_86 : Prepared 36 86 := Or.inr ⟨base36_86,init36_86⟩
def base36_87 : Nat := baseWord 36 87
theorem init36_87 : initialOK (boxAt 36 87) (cachedGrid 36 87) base36_87 = true ∧
    basicTree 36 87 base36_87 = true := by
  have h : (initialOK (boxAt 36 87) (cachedGrid 36 87) base36_87 &&
      basicTree 36 87 base36_87) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_87 : Prepared 36 87 := Or.inr ⟨base36_87,init36_87⟩
def base36_88 : Nat := baseWord 36 88
theorem init36_88 : initialOK (boxAt 36 88) (cachedGrid 36 88) base36_88 = true ∧
    basicTree 36 88 base36_88 = true := by
  have h : (initialOK (boxAt 36 88) (cachedGrid 36 88) base36_88 &&
      basicTree 36 88 base36_88) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_88 : Prepared 36 88 := Or.inr ⟨base36_88,init36_88⟩
def base36_89 : Nat := baseWord 36 89
theorem init36_89 : initialOK (boxAt 36 89) (cachedGrid 36 89) base36_89 = true ∧
    basicTree 36 89 base36_89 = true := by
  have h : (initialOK (boxAt 36 89) (cachedGrid 36 89) base36_89 &&
      basicTree 36 89 base36_89) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_89 : Prepared 36 89 := Or.inr ⟨base36_89,init36_89⟩
def base36_90 : Nat := baseWord 36 90
theorem init36_90 : initialOK (boxAt 36 90) (cachedGrid 36 90) base36_90 = true ∧
    basicTree 36 90 base36_90 = true := by
  have h : (initialOK (boxAt 36 90) (cachedGrid 36 90) base36_90 &&
      basicTree 36 90 base36_90) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_90 : Prepared 36 90 := Or.inr ⟨base36_90,init36_90⟩
def base36_91 : Nat := baseWord 36 91
theorem init36_91 : initialOK (boxAt 36 91) (cachedGrid 36 91) base36_91 = true ∧
    basicTree 36 91 base36_91 = true := by
  have h : (initialOK (boxAt 36 91) (cachedGrid 36 91) base36_91 &&
      basicTree 36 91 base36_91) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_91 : Prepared 36 91 := Or.inr ⟨base36_91,init36_91⟩
def base36_92 : Nat := baseWord 36 92
theorem init36_92 : initialOK (boxAt 36 92) (cachedGrid 36 92) base36_92 = true ∧
    basicTree 36 92 base36_92 = true := by
  have h : (initialOK (boxAt 36 92) (cachedGrid 36 92) base36_92 &&
      basicTree 36 92 base36_92) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_92 : Prepared 36 92 := Or.inr ⟨base36_92,init36_92⟩
def base36_93 : Nat := baseWord 36 93
theorem init36_93 : initialOK (boxAt 36 93) (cachedGrid 36 93) base36_93 = true ∧
    basicTree 36 93 base36_93 = true := by
  have h : (initialOK (boxAt 36 93) (cachedGrid 36 93) base36_93 &&
      basicTree 36 93 base36_93) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_93 : Prepared 36 93 := Or.inr ⟨base36_93,init36_93⟩
def base36_94 : Nat := baseWord 36 94
theorem init36_94 : initialOK (boxAt 36 94) (cachedGrid 36 94) base36_94 = true ∧
    basicTree 36 94 base36_94 = true := by
  have h : (initialOK (boxAt 36 94) (cachedGrid 36 94) base36_94 &&
      basicTree 36 94 base36_94) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_94 : Prepared 36 94 := Or.inr ⟨base36_94,init36_94⟩
def base36_95 : Nat := baseWord 36 95
theorem init36_95 : initialOK (boxAt 36 95) (cachedGrid 36 95) base36_95 = true ∧
    basicTree 36 95 base36_95 = true := by
  have h : (initialOK (boxAt 36 95) (cachedGrid 36 95) base36_95 &&
      basicTree 36 95 base36_95) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_95 : Prepared 36 95 := Or.inr ⟨base36_95,init36_95⟩

end Stage8Universal.D512
