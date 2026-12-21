import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base29_80 : Nat := baseWord 29 80
theorem init29_80 : initialOK (boxAt 29 80) (cachedGrid 29 80) base29_80 = true ∧
    basicTree 29 80 base29_80 = true := by
  have h : (initialOK (boxAt 29 80) (cachedGrid 29 80) base29_80 &&
      basicTree 29 80 base29_80) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_80 : Prepared 29 80 := Or.inr ⟨base29_80,init29_80⟩
def base29_81 : Nat := baseWord 29 81
theorem init29_81 : initialOK (boxAt 29 81) (cachedGrid 29 81) base29_81 = true ∧
    basicTree 29 81 base29_81 = true := by
  have h : (initialOK (boxAt 29 81) (cachedGrid 29 81) base29_81 &&
      basicTree 29 81 base29_81) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_81 : Prepared 29 81 := Or.inr ⟨base29_81,init29_81⟩
def base29_82 : Nat := baseWord 29 82
theorem init29_82 : initialOK (boxAt 29 82) (cachedGrid 29 82) base29_82 = true ∧
    basicTree 29 82 base29_82 = true := by
  have h : (initialOK (boxAt 29 82) (cachedGrid 29 82) base29_82 &&
      basicTree 29 82 base29_82) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_82 : Prepared 29 82 := Or.inr ⟨base29_82,init29_82⟩
def base29_83 : Nat := baseWord 29 83
theorem init29_83 : initialOK (boxAt 29 83) (cachedGrid 29 83) base29_83 = true ∧
    basicTree 29 83 base29_83 = true := by
  have h : (initialOK (boxAt 29 83) (cachedGrid 29 83) base29_83 &&
      basicTree 29 83 base29_83) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_83 : Prepared 29 83 := Or.inr ⟨base29_83,init29_83⟩
def base29_84 : Nat := baseWord 29 84
theorem init29_84 : initialOK (boxAt 29 84) (cachedGrid 29 84) base29_84 = true ∧
    basicTree 29 84 base29_84 = true := by
  have h : (initialOK (boxAt 29 84) (cachedGrid 29 84) base29_84 &&
      basicTree 29 84 base29_84) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_84 : Prepared 29 84 := Or.inr ⟨base29_84,init29_84⟩
def base29_85 : Nat := baseWord 29 85
theorem init29_85 : initialOK (boxAt 29 85) (cachedGrid 29 85) base29_85 = true ∧
    basicTree 29 85 base29_85 = true := by
  have h : (initialOK (boxAt 29 85) (cachedGrid 29 85) base29_85 &&
      basicTree 29 85 base29_85) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_85 : Prepared 29 85 := Or.inr ⟨base29_85,init29_85⟩
def base29_86 : Nat := baseWord 29 86
theorem init29_86 : initialOK (boxAt 29 86) (cachedGrid 29 86) base29_86 = true ∧
    basicTree 29 86 base29_86 = true := by
  have h : (initialOK (boxAt 29 86) (cachedGrid 29 86) base29_86 &&
      basicTree 29 86 base29_86) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_86 : Prepared 29 86 := Or.inr ⟨base29_86,init29_86⟩
def base29_87 : Nat := baseWord 29 87
theorem init29_87 : initialOK (boxAt 29 87) (cachedGrid 29 87) base29_87 = true ∧
    basicTree 29 87 base29_87 = true := by
  have h : (initialOK (boxAt 29 87) (cachedGrid 29 87) base29_87 &&
      basicTree 29 87 base29_87) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_87 : Prepared 29 87 := Or.inr ⟨base29_87,init29_87⟩
def base29_88 : Nat := baseWord 29 88
theorem init29_88 : initialOK (boxAt 29 88) (cachedGrid 29 88) base29_88 = true ∧
    basicTree 29 88 base29_88 = true := by
  have h : (initialOK (boxAt 29 88) (cachedGrid 29 88) base29_88 &&
      basicTree 29 88 base29_88) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_88 : Prepared 29 88 := Or.inr ⟨base29_88,init29_88⟩
def base29_89 : Nat := baseWord 29 89
theorem init29_89 : initialOK (boxAt 29 89) (cachedGrid 29 89) base29_89 = true ∧
    basicTree 29 89 base29_89 = true := by
  have h : (initialOK (boxAt 29 89) (cachedGrid 29 89) base29_89 &&
      basicTree 29 89 base29_89) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_89 : Prepared 29 89 := Or.inr ⟨base29_89,init29_89⟩
def base29_90 : Nat := baseWord 29 90
theorem init29_90 : initialOK (boxAt 29 90) (cachedGrid 29 90) base29_90 = true ∧
    basicTree 29 90 base29_90 = true := by
  have h : (initialOK (boxAt 29 90) (cachedGrid 29 90) base29_90 &&
      basicTree 29 90 base29_90) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_90 : Prepared 29 90 := Or.inr ⟨base29_90,init29_90⟩
def base29_91 : Nat := baseWord 29 91
theorem init29_91 : initialOK (boxAt 29 91) (cachedGrid 29 91) base29_91 = true ∧
    basicTree 29 91 base29_91 = true := by
  have h : (initialOK (boxAt 29 91) (cachedGrid 29 91) base29_91 &&
      basicTree 29 91 base29_91) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_91 : Prepared 29 91 := Or.inr ⟨base29_91,init29_91⟩
def base29_92 : Nat := baseWord 29 92
theorem init29_92 : initialOK (boxAt 29 92) (cachedGrid 29 92) base29_92 = true ∧
    basicTree 29 92 base29_92 = true := by
  have h : (initialOK (boxAt 29 92) (cachedGrid 29 92) base29_92 &&
      basicTree 29 92 base29_92) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_92 : Prepared 29 92 := Or.inr ⟨base29_92,init29_92⟩
def base29_93 : Nat := baseWord 29 93
theorem init29_93 : initialOK (boxAt 29 93) (cachedGrid 29 93) base29_93 = true ∧
    basicTree 29 93 base29_93 = true := by
  have h : (initialOK (boxAt 29 93) (cachedGrid 29 93) base29_93 &&
      basicTree 29 93 base29_93) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_93 : Prepared 29 93 := Or.inr ⟨base29_93,init29_93⟩
def base29_94 : Nat := baseWord 29 94
theorem init29_94 : initialOK (boxAt 29 94) (cachedGrid 29 94) base29_94 = true ∧
    basicTree 29 94 base29_94 = true := by
  have h : (initialOK (boxAt 29 94) (cachedGrid 29 94) base29_94 &&
      basicTree 29 94 base29_94) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_94 : Prepared 29 94 := Or.inr ⟨base29_94,init29_94⟩
def base29_95 : Nat := baseWord 29 95
theorem init29_95 : initialOK (boxAt 29 95) (cachedGrid 29 95) base29_95 = true ∧
    basicTree 29 95 base29_95 = true := by
  have h : (initialOK (boxAt 29 95) (cachedGrid 29 95) base29_95 &&
      basicTree 29 95 base29_95) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_95 : Prepared 29 95 := Or.inr ⟨base29_95,init29_95⟩

end Stage8Universal.D512
