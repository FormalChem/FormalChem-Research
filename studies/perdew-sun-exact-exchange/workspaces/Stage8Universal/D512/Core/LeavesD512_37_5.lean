import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base37_80 : Nat := baseWord 37 80
theorem init37_80 : initialOK (boxAt 37 80) (cachedGrid 37 80) base37_80 = true ∧
    basicTree 37 80 base37_80 = true := by
  have h : (initialOK (boxAt 37 80) (cachedGrid 37 80) base37_80 &&
      basicTree 37 80 base37_80) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_80 : Prepared 37 80 := Or.inr ⟨base37_80,init37_80⟩
def base37_81 : Nat := baseWord 37 81
theorem init37_81 : initialOK (boxAt 37 81) (cachedGrid 37 81) base37_81 = true ∧
    basicTree 37 81 base37_81 = true := by
  have h : (initialOK (boxAt 37 81) (cachedGrid 37 81) base37_81 &&
      basicTree 37 81 base37_81) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_81 : Prepared 37 81 := Or.inr ⟨base37_81,init37_81⟩
def base37_82 : Nat := baseWord 37 82
theorem init37_82 : initialOK (boxAt 37 82) (cachedGrid 37 82) base37_82 = true ∧
    basicTree 37 82 base37_82 = true := by
  have h : (initialOK (boxAt 37 82) (cachedGrid 37 82) base37_82 &&
      basicTree 37 82 base37_82) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_82 : Prepared 37 82 := Or.inr ⟨base37_82,init37_82⟩
def base37_83 : Nat := baseWord 37 83
theorem init37_83 : initialOK (boxAt 37 83) (cachedGrid 37 83) base37_83 = true ∧
    basicTree 37 83 base37_83 = true := by
  have h : (initialOK (boxAt 37 83) (cachedGrid 37 83) base37_83 &&
      basicTree 37 83 base37_83) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_83 : Prepared 37 83 := Or.inr ⟨base37_83,init37_83⟩
def base37_84 : Nat := baseWord 37 84
theorem init37_84 : initialOK (boxAt 37 84) (cachedGrid 37 84) base37_84 = true ∧
    basicTree 37 84 base37_84 = true := by
  have h : (initialOK (boxAt 37 84) (cachedGrid 37 84) base37_84 &&
      basicTree 37 84 base37_84) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_84 : Prepared 37 84 := Or.inr ⟨base37_84,init37_84⟩
def base37_85 : Nat := baseWord 37 85
theorem init37_85 : initialOK (boxAt 37 85) (cachedGrid 37 85) base37_85 = true ∧
    basicTree 37 85 base37_85 = true := by
  have h : (initialOK (boxAt 37 85) (cachedGrid 37 85) base37_85 &&
      basicTree 37 85 base37_85) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_85 : Prepared 37 85 := Or.inr ⟨base37_85,init37_85⟩
def base37_86 : Nat := baseWord 37 86
theorem init37_86 : initialOK (boxAt 37 86) (cachedGrid 37 86) base37_86 = true ∧
    basicTree 37 86 base37_86 = true := by
  have h : (initialOK (boxAt 37 86) (cachedGrid 37 86) base37_86 &&
      basicTree 37 86 base37_86) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_86 : Prepared 37 86 := Or.inr ⟨base37_86,init37_86⟩
def base37_87 : Nat := baseWord 37 87
theorem init37_87 : initialOK (boxAt 37 87) (cachedGrid 37 87) base37_87 = true ∧
    basicTree 37 87 base37_87 = true := by
  have h : (initialOK (boxAt 37 87) (cachedGrid 37 87) base37_87 &&
      basicTree 37 87 base37_87) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_87 : Prepared 37 87 := Or.inr ⟨base37_87,init37_87⟩
def base37_88 : Nat := baseWord 37 88
theorem init37_88 : initialOK (boxAt 37 88) (cachedGrid 37 88) base37_88 = true ∧
    basicTree 37 88 base37_88 = true := by
  have h : (initialOK (boxAt 37 88) (cachedGrid 37 88) base37_88 &&
      basicTree 37 88 base37_88) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_88 : Prepared 37 88 := Or.inr ⟨base37_88,init37_88⟩
def base37_89 : Nat := baseWord 37 89
theorem init37_89 : initialOK (boxAt 37 89) (cachedGrid 37 89) base37_89 = true ∧
    basicTree 37 89 base37_89 = true := by
  have h : (initialOK (boxAt 37 89) (cachedGrid 37 89) base37_89 &&
      basicTree 37 89 base37_89) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_89 : Prepared 37 89 := Or.inr ⟨base37_89,init37_89⟩
def base37_90 : Nat := baseWord 37 90
theorem init37_90 : initialOK (boxAt 37 90) (cachedGrid 37 90) base37_90 = true ∧
    basicTree 37 90 base37_90 = true := by
  have h : (initialOK (boxAt 37 90) (cachedGrid 37 90) base37_90 &&
      basicTree 37 90 base37_90) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_90 : Prepared 37 90 := Or.inr ⟨base37_90,init37_90⟩
def base37_91 : Nat := baseWord 37 91
theorem init37_91 : initialOK (boxAt 37 91) (cachedGrid 37 91) base37_91 = true ∧
    basicTree 37 91 base37_91 = true := by
  have h : (initialOK (boxAt 37 91) (cachedGrid 37 91) base37_91 &&
      basicTree 37 91 base37_91) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_91 : Prepared 37 91 := Or.inr ⟨base37_91,init37_91⟩
def base37_92 : Nat := baseWord 37 92
theorem init37_92 : initialOK (boxAt 37 92) (cachedGrid 37 92) base37_92 = true ∧
    basicTree 37 92 base37_92 = true := by
  have h : (initialOK (boxAt 37 92) (cachedGrid 37 92) base37_92 &&
      basicTree 37 92 base37_92) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_92 : Prepared 37 92 := Or.inr ⟨base37_92,init37_92⟩
def base37_93 : Nat := baseWord 37 93
theorem init37_93 : initialOK (boxAt 37 93) (cachedGrid 37 93) base37_93 = true ∧
    basicTree 37 93 base37_93 = true := by
  have h : (initialOK (boxAt 37 93) (cachedGrid 37 93) base37_93 &&
      basicTree 37 93 base37_93) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_93 : Prepared 37 93 := Or.inr ⟨base37_93,init37_93⟩
def base37_94 : Nat := baseWord 37 94
theorem init37_94 : initialOK (boxAt 37 94) (cachedGrid 37 94) base37_94 = true ∧
    basicTree 37 94 base37_94 = true := by
  have h : (initialOK (boxAt 37 94) (cachedGrid 37 94) base37_94 &&
      basicTree 37 94 base37_94) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_94 : Prepared 37 94 := Or.inr ⟨base37_94,init37_94⟩
def base37_95 : Nat := baseWord 37 95
theorem init37_95 : initialOK (boxAt 37 95) (cachedGrid 37 95) base37_95 = true ∧
    basicTree 37 95 base37_95 = true := by
  have h : (initialOK (boxAt 37 95) (cachedGrid 37 95) base37_95 &&
      basicTree 37 95 base37_95) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_95 : Prepared 37 95 := Or.inr ⟨base37_95,init37_95⟩

end Stage8Universal.D512
