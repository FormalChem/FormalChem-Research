import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_80 : Nat := baseWord 9 80
theorem init9_80 : initialOK (boxAt 9 80) (cachedGrid 9 80) base9_80 = true ∧
    basicTree 9 80 base9_80 = true := by
  have h : (initialOK (boxAt 9 80) (cachedGrid 9 80) base9_80 &&
      basicTree 9 80 base9_80) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_80 : Prepared 9 80 := Or.inr ⟨base9_80,init9_80⟩
def base9_81 : Nat := baseWord 9 81
theorem init9_81 : initialOK (boxAt 9 81) (cachedGrid 9 81) base9_81 = true ∧
    basicTree 9 81 base9_81 = true := by
  have h : (initialOK (boxAt 9 81) (cachedGrid 9 81) base9_81 &&
      basicTree 9 81 base9_81) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_81 : Prepared 9 81 := Or.inr ⟨base9_81,init9_81⟩
def base9_82 : Nat := baseWord 9 82
theorem init9_82 : initialOK (boxAt 9 82) (cachedGrid 9 82) base9_82 = true ∧
    basicTree 9 82 base9_82 = true := by
  have h : (initialOK (boxAt 9 82) (cachedGrid 9 82) base9_82 &&
      basicTree 9 82 base9_82) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_82 : Prepared 9 82 := Or.inr ⟨base9_82,init9_82⟩
def base9_83 : Nat := baseWord 9 83
theorem init9_83 : initialOK (boxAt 9 83) (cachedGrid 9 83) base9_83 = true ∧
    basicTree 9 83 base9_83 = true := by
  have h : (initialOK (boxAt 9 83) (cachedGrid 9 83) base9_83 &&
      basicTree 9 83 base9_83) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_83 : Prepared 9 83 := Or.inr ⟨base9_83,init9_83⟩
def base9_84 : Nat := baseWord 9 84
theorem init9_84 : initialOK (boxAt 9 84) (cachedGrid 9 84) base9_84 = true ∧
    basicTree 9 84 base9_84 = true := by
  have h : (initialOK (boxAt 9 84) (cachedGrid 9 84) base9_84 &&
      basicTree 9 84 base9_84) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_84 : Prepared 9 84 := Or.inr ⟨base9_84,init9_84⟩
def base9_85 : Nat := baseWord 9 85
theorem init9_85 : initialOK (boxAt 9 85) (cachedGrid 9 85) base9_85 = true ∧
    basicTree 9 85 base9_85 = true := by
  have h : (initialOK (boxAt 9 85) (cachedGrid 9 85) base9_85 &&
      basicTree 9 85 base9_85) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_85 : Prepared 9 85 := Or.inr ⟨base9_85,init9_85⟩
def base9_86 : Nat := baseWord 9 86
theorem init9_86 : initialOK (boxAt 9 86) (cachedGrid 9 86) base9_86 = true ∧
    basicTree 9 86 base9_86 = true := by
  have h : (initialOK (boxAt 9 86) (cachedGrid 9 86) base9_86 &&
      basicTree 9 86 base9_86) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_86 : Prepared 9 86 := Or.inr ⟨base9_86,init9_86⟩
def base9_87 : Nat := baseWord 9 87
theorem init9_87 : initialOK (boxAt 9 87) (cachedGrid 9 87) base9_87 = true ∧
    basicTree 9 87 base9_87 = true := by
  have h : (initialOK (boxAt 9 87) (cachedGrid 9 87) base9_87 &&
      basicTree 9 87 base9_87) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_87 : Prepared 9 87 := Or.inr ⟨base9_87,init9_87⟩
def base9_88 : Nat := baseWord 9 88
theorem init9_88 : initialOK (boxAt 9 88) (cachedGrid 9 88) base9_88 = true ∧
    basicTree 9 88 base9_88 = true := by
  have h : (initialOK (boxAt 9 88) (cachedGrid 9 88) base9_88 &&
      basicTree 9 88 base9_88) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_88 : Prepared 9 88 := Or.inr ⟨base9_88,init9_88⟩
def base9_89 : Nat := baseWord 9 89
theorem init9_89 : initialOK (boxAt 9 89) (cachedGrid 9 89) base9_89 = true ∧
    basicTree 9 89 base9_89 = true := by
  have h : (initialOK (boxAt 9 89) (cachedGrid 9 89) base9_89 &&
      basicTree 9 89 base9_89) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_89 : Prepared 9 89 := Or.inr ⟨base9_89,init9_89⟩
def base9_90 : Nat := baseWord 9 90
theorem init9_90 : initialOK (boxAt 9 90) (cachedGrid 9 90) base9_90 = true ∧
    basicTree 9 90 base9_90 = true := by
  have h : (initialOK (boxAt 9 90) (cachedGrid 9 90) base9_90 &&
      basicTree 9 90 base9_90) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_90 : Prepared 9 90 := Or.inr ⟨base9_90,init9_90⟩
def base9_91 : Nat := baseWord 9 91
theorem init9_91 : initialOK (boxAt 9 91) (cachedGrid 9 91) base9_91 = true ∧
    basicTree 9 91 base9_91 = true := by
  have h : (initialOK (boxAt 9 91) (cachedGrid 9 91) base9_91 &&
      basicTree 9 91 base9_91) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_91 : Prepared 9 91 := Or.inr ⟨base9_91,init9_91⟩
def base9_92 : Nat := baseWord 9 92
theorem init9_92 : initialOK (boxAt 9 92) (cachedGrid 9 92) base9_92 = true ∧
    basicTree 9 92 base9_92 = true := by
  have h : (initialOK (boxAt 9 92) (cachedGrid 9 92) base9_92 &&
      basicTree 9 92 base9_92) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_92 : Prepared 9 92 := Or.inr ⟨base9_92,init9_92⟩
def base9_93 : Nat := baseWord 9 93
theorem init9_93 : initialOK (boxAt 9 93) (cachedGrid 9 93) base9_93 = true ∧
    basicTree 9 93 base9_93 = true := by
  have h : (initialOK (boxAt 9 93) (cachedGrid 9 93) base9_93 &&
      basicTree 9 93 base9_93) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_93 : Prepared 9 93 := Or.inr ⟨base9_93,init9_93⟩
def base9_94 : Nat := baseWord 9 94
theorem init9_94 : initialOK (boxAt 9 94) (cachedGrid 9 94) base9_94 = true ∧
    basicTree 9 94 base9_94 = true := by
  have h : (initialOK (boxAt 9 94) (cachedGrid 9 94) base9_94 &&
      basicTree 9 94 base9_94) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_94 : Prepared 9 94 := Or.inr ⟨base9_94,init9_94⟩
def base9_95 : Nat := baseWord 9 95
theorem init9_95 : initialOK (boxAt 9 95) (cachedGrid 9 95) base9_95 = true ∧
    basicTree 9 95 base9_95 = true := by
  have h : (initialOK (boxAt 9 95) (cachedGrid 9 95) base9_95 &&
      basicTree 9 95 base9_95) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_95 : Prepared 9 95 := Or.inr ⟨base9_95,init9_95⟩

end Stage8Universal.D512
