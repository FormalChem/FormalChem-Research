import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_80 : Nat := baseWord 17 80
theorem init17_80 : initialOK (boxAt 17 80) (cachedGrid 17 80) base17_80 = true ∧
    basicTree 17 80 base17_80 = true := by
  have h : (initialOK (boxAt 17 80) (cachedGrid 17 80) base17_80 &&
      basicTree 17 80 base17_80) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_80 : Prepared 17 80 := Or.inr ⟨base17_80,init17_80⟩
def base17_81 : Nat := baseWord 17 81
theorem init17_81 : initialOK (boxAt 17 81) (cachedGrid 17 81) base17_81 = true ∧
    basicTree 17 81 base17_81 = true := by
  have h : (initialOK (boxAt 17 81) (cachedGrid 17 81) base17_81 &&
      basicTree 17 81 base17_81) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_81 : Prepared 17 81 := Or.inr ⟨base17_81,init17_81⟩
def base17_82 : Nat := baseWord 17 82
theorem init17_82 : initialOK (boxAt 17 82) (cachedGrid 17 82) base17_82 = true ∧
    basicTree 17 82 base17_82 = true := by
  have h : (initialOK (boxAt 17 82) (cachedGrid 17 82) base17_82 &&
      basicTree 17 82 base17_82) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_82 : Prepared 17 82 := Or.inr ⟨base17_82,init17_82⟩
def base17_83 : Nat := baseWord 17 83
theorem init17_83 : initialOK (boxAt 17 83) (cachedGrid 17 83) base17_83 = true ∧
    basicTree 17 83 base17_83 = true := by
  have h : (initialOK (boxAt 17 83) (cachedGrid 17 83) base17_83 &&
      basicTree 17 83 base17_83) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_83 : Prepared 17 83 := Or.inr ⟨base17_83,init17_83⟩
def base17_84 : Nat := baseWord 17 84
theorem init17_84 : initialOK (boxAt 17 84) (cachedGrid 17 84) base17_84 = true ∧
    basicTree 17 84 base17_84 = true := by
  have h : (initialOK (boxAt 17 84) (cachedGrid 17 84) base17_84 &&
      basicTree 17 84 base17_84) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_84 : Prepared 17 84 := Or.inr ⟨base17_84,init17_84⟩
def base17_85 : Nat := baseWord 17 85
theorem init17_85 : initialOK (boxAt 17 85) (cachedGrid 17 85) base17_85 = true ∧
    basicTree 17 85 base17_85 = true := by
  have h : (initialOK (boxAt 17 85) (cachedGrid 17 85) base17_85 &&
      basicTree 17 85 base17_85) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_85 : Prepared 17 85 := Or.inr ⟨base17_85,init17_85⟩
def base17_86 : Nat := baseWord 17 86
theorem init17_86 : initialOK (boxAt 17 86) (cachedGrid 17 86) base17_86 = true ∧
    basicTree 17 86 base17_86 = true := by
  have h : (initialOK (boxAt 17 86) (cachedGrid 17 86) base17_86 &&
      basicTree 17 86 base17_86) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_86 : Prepared 17 86 := Or.inr ⟨base17_86,init17_86⟩
def base17_87 : Nat := baseWord 17 87
theorem init17_87 : initialOK (boxAt 17 87) (cachedGrid 17 87) base17_87 = true ∧
    basicTree 17 87 base17_87 = true := by
  have h : (initialOK (boxAt 17 87) (cachedGrid 17 87) base17_87 &&
      basicTree 17 87 base17_87) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_87 : Prepared 17 87 := Or.inr ⟨base17_87,init17_87⟩
def base17_88 : Nat := baseWord 17 88
theorem init17_88 : initialOK (boxAt 17 88) (cachedGrid 17 88) base17_88 = true ∧
    basicTree 17 88 base17_88 = true := by
  have h : (initialOK (boxAt 17 88) (cachedGrid 17 88) base17_88 &&
      basicTree 17 88 base17_88) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_88 : Prepared 17 88 := Or.inr ⟨base17_88,init17_88⟩
def base17_89 : Nat := baseWord 17 89
theorem init17_89 : initialOK (boxAt 17 89) (cachedGrid 17 89) base17_89 = true ∧
    basicTree 17 89 base17_89 = true := by
  have h : (initialOK (boxAt 17 89) (cachedGrid 17 89) base17_89 &&
      basicTree 17 89 base17_89) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_89 : Prepared 17 89 := Or.inr ⟨base17_89,init17_89⟩
def base17_90 : Nat := baseWord 17 90
theorem init17_90 : initialOK (boxAt 17 90) (cachedGrid 17 90) base17_90 = true ∧
    basicTree 17 90 base17_90 = true := by
  have h : (initialOK (boxAt 17 90) (cachedGrid 17 90) base17_90 &&
      basicTree 17 90 base17_90) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_90 : Prepared 17 90 := Or.inr ⟨base17_90,init17_90⟩
def base17_91 : Nat := baseWord 17 91
theorem init17_91 : initialOK (boxAt 17 91) (cachedGrid 17 91) base17_91 = true ∧
    basicTree 17 91 base17_91 = true := by
  have h : (initialOK (boxAt 17 91) (cachedGrid 17 91) base17_91 &&
      basicTree 17 91 base17_91) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_91 : Prepared 17 91 := Or.inr ⟨base17_91,init17_91⟩
def base17_92 : Nat := baseWord 17 92
theorem init17_92 : initialOK (boxAt 17 92) (cachedGrid 17 92) base17_92 = true ∧
    basicTree 17 92 base17_92 = true := by
  have h : (initialOK (boxAt 17 92) (cachedGrid 17 92) base17_92 &&
      basicTree 17 92 base17_92) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_92 : Prepared 17 92 := Or.inr ⟨base17_92,init17_92⟩
def base17_93 : Nat := baseWord 17 93
theorem init17_93 : initialOK (boxAt 17 93) (cachedGrid 17 93) base17_93 = true ∧
    basicTree 17 93 base17_93 = true := by
  have h : (initialOK (boxAt 17 93) (cachedGrid 17 93) base17_93 &&
      basicTree 17 93 base17_93) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_93 : Prepared 17 93 := Or.inr ⟨base17_93,init17_93⟩
def base17_94 : Nat := baseWord 17 94
theorem init17_94 : initialOK (boxAt 17 94) (cachedGrid 17 94) base17_94 = true ∧
    basicTree 17 94 base17_94 = true := by
  have h : (initialOK (boxAt 17 94) (cachedGrid 17 94) base17_94 &&
      basicTree 17 94 base17_94) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_94 : Prepared 17 94 := Or.inr ⟨base17_94,init17_94⟩
def base17_95 : Nat := baseWord 17 95
theorem init17_95 : initialOK (boxAt 17 95) (cachedGrid 17 95) base17_95 = true ∧
    basicTree 17 95 base17_95 = true := by
  have h : (initialOK (boxAt 17 95) (cachedGrid 17 95) base17_95 &&
      basicTree 17 95 base17_95) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_95 : Prepared 17 95 := Or.inr ⟨base17_95,init17_95⟩

end Stage8Universal.D512
