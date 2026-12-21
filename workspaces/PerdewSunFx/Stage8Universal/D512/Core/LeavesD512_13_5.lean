import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base13_80 : Nat := baseWord 13 80
theorem init13_80 : initialOK (boxAt 13 80) (cachedGrid 13 80) base13_80 = true ∧
    basicTree 13 80 base13_80 = true := by
  have h : (initialOK (boxAt 13 80) (cachedGrid 13 80) base13_80 &&
      basicTree 13 80 base13_80) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_80 : Prepared 13 80 := Or.inr ⟨base13_80,init13_80⟩
def base13_81 : Nat := baseWord 13 81
theorem init13_81 : initialOK (boxAt 13 81) (cachedGrid 13 81) base13_81 = true ∧
    basicTree 13 81 base13_81 = true := by
  have h : (initialOK (boxAt 13 81) (cachedGrid 13 81) base13_81 &&
      basicTree 13 81 base13_81) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_81 : Prepared 13 81 := Or.inr ⟨base13_81,init13_81⟩
def base13_82 : Nat := baseWord 13 82
theorem init13_82 : initialOK (boxAt 13 82) (cachedGrid 13 82) base13_82 = true ∧
    basicTree 13 82 base13_82 = true := by
  have h : (initialOK (boxAt 13 82) (cachedGrid 13 82) base13_82 &&
      basicTree 13 82 base13_82) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_82 : Prepared 13 82 := Or.inr ⟨base13_82,init13_82⟩
def base13_83 : Nat := baseWord 13 83
theorem init13_83 : initialOK (boxAt 13 83) (cachedGrid 13 83) base13_83 = true ∧
    basicTree 13 83 base13_83 = true := by
  have h : (initialOK (boxAt 13 83) (cachedGrid 13 83) base13_83 &&
      basicTree 13 83 base13_83) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_83 : Prepared 13 83 := Or.inr ⟨base13_83,init13_83⟩
def base13_84 : Nat := baseWord 13 84
theorem init13_84 : initialOK (boxAt 13 84) (cachedGrid 13 84) base13_84 = true ∧
    basicTree 13 84 base13_84 = true := by
  have h : (initialOK (boxAt 13 84) (cachedGrid 13 84) base13_84 &&
      basicTree 13 84 base13_84) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_84 : Prepared 13 84 := Or.inr ⟨base13_84,init13_84⟩
def base13_85 : Nat := baseWord 13 85
theorem init13_85 : initialOK (boxAt 13 85) (cachedGrid 13 85) base13_85 = true ∧
    basicTree 13 85 base13_85 = true := by
  have h : (initialOK (boxAt 13 85) (cachedGrid 13 85) base13_85 &&
      basicTree 13 85 base13_85) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_85 : Prepared 13 85 := Or.inr ⟨base13_85,init13_85⟩
def base13_86 : Nat := baseWord 13 86
theorem init13_86 : initialOK (boxAt 13 86) (cachedGrid 13 86) base13_86 = true ∧
    basicTree 13 86 base13_86 = true := by
  have h : (initialOK (boxAt 13 86) (cachedGrid 13 86) base13_86 &&
      basicTree 13 86 base13_86) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_86 : Prepared 13 86 := Or.inr ⟨base13_86,init13_86⟩
def base13_87 : Nat := baseWord 13 87
theorem init13_87 : initialOK (boxAt 13 87) (cachedGrid 13 87) base13_87 = true ∧
    basicTree 13 87 base13_87 = true := by
  have h : (initialOK (boxAt 13 87) (cachedGrid 13 87) base13_87 &&
      basicTree 13 87 base13_87) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_87 : Prepared 13 87 := Or.inr ⟨base13_87,init13_87⟩
def base13_88 : Nat := baseWord 13 88
theorem init13_88 : initialOK (boxAt 13 88) (cachedGrid 13 88) base13_88 = true ∧
    basicTree 13 88 base13_88 = true := by
  have h : (initialOK (boxAt 13 88) (cachedGrid 13 88) base13_88 &&
      basicTree 13 88 base13_88) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_88 : Prepared 13 88 := Or.inr ⟨base13_88,init13_88⟩
def base13_89 : Nat := baseWord 13 89
theorem init13_89 : initialOK (boxAt 13 89) (cachedGrid 13 89) base13_89 = true ∧
    basicTree 13 89 base13_89 = true := by
  have h : (initialOK (boxAt 13 89) (cachedGrid 13 89) base13_89 &&
      basicTree 13 89 base13_89) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_89 : Prepared 13 89 := Or.inr ⟨base13_89,init13_89⟩
def base13_90 : Nat := baseWord 13 90
theorem init13_90 : initialOK (boxAt 13 90) (cachedGrid 13 90) base13_90 = true ∧
    basicTree 13 90 base13_90 = true := by
  have h : (initialOK (boxAt 13 90) (cachedGrid 13 90) base13_90 &&
      basicTree 13 90 base13_90) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_90 : Prepared 13 90 := Or.inr ⟨base13_90,init13_90⟩
def base13_91 : Nat := baseWord 13 91
theorem init13_91 : initialOK (boxAt 13 91) (cachedGrid 13 91) base13_91 = true ∧
    basicTree 13 91 base13_91 = true := by
  have h : (initialOK (boxAt 13 91) (cachedGrid 13 91) base13_91 &&
      basicTree 13 91 base13_91) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_91 : Prepared 13 91 := Or.inr ⟨base13_91,init13_91⟩
def base13_92 : Nat := baseWord 13 92
theorem init13_92 : initialOK (boxAt 13 92) (cachedGrid 13 92) base13_92 = true ∧
    basicTree 13 92 base13_92 = true := by
  have h : (initialOK (boxAt 13 92) (cachedGrid 13 92) base13_92 &&
      basicTree 13 92 base13_92) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_92 : Prepared 13 92 := Or.inr ⟨base13_92,init13_92⟩
def base13_93 : Nat := baseWord 13 93
theorem init13_93 : initialOK (boxAt 13 93) (cachedGrid 13 93) base13_93 = true ∧
    basicTree 13 93 base13_93 = true := by
  have h : (initialOK (boxAt 13 93) (cachedGrid 13 93) base13_93 &&
      basicTree 13 93 base13_93) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_93 : Prepared 13 93 := Or.inr ⟨base13_93,init13_93⟩
def base13_94 : Nat := baseWord 13 94
theorem init13_94 : initialOK (boxAt 13 94) (cachedGrid 13 94) base13_94 = true ∧
    basicTree 13 94 base13_94 = true := by
  have h : (initialOK (boxAt 13 94) (cachedGrid 13 94) base13_94 &&
      basicTree 13 94 base13_94) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_94 : Prepared 13 94 := Or.inr ⟨base13_94,init13_94⟩
def base13_95 : Nat := baseWord 13 95
theorem init13_95 : initialOK (boxAt 13 95) (cachedGrid 13 95) base13_95 = true ∧
    basicTree 13 95 base13_95 = true := by
  have h : (initialOK (boxAt 13 95) (cachedGrid 13 95) base13_95 &&
      basicTree 13 95 base13_95) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_95 : Prepared 13 95 := Or.inr ⟨base13_95,init13_95⟩

end Stage8Universal.D512
