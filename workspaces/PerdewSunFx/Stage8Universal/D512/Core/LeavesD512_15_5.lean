import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base15_80 : Nat := baseWord 15 80
theorem init15_80 : initialOK (boxAt 15 80) (cachedGrid 15 80) base15_80 = true ∧
    basicTree 15 80 base15_80 = true := by
  have h : (initialOK (boxAt 15 80) (cachedGrid 15 80) base15_80 &&
      basicTree 15 80 base15_80) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_80 : Prepared 15 80 := Or.inr ⟨base15_80,init15_80⟩
def base15_81 : Nat := baseWord 15 81
theorem init15_81 : initialOK (boxAt 15 81) (cachedGrid 15 81) base15_81 = true ∧
    basicTree 15 81 base15_81 = true := by
  have h : (initialOK (boxAt 15 81) (cachedGrid 15 81) base15_81 &&
      basicTree 15 81 base15_81) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_81 : Prepared 15 81 := Or.inr ⟨base15_81,init15_81⟩
def base15_82 : Nat := baseWord 15 82
theorem init15_82 : initialOK (boxAt 15 82) (cachedGrid 15 82) base15_82 = true ∧
    basicTree 15 82 base15_82 = true := by
  have h : (initialOK (boxAt 15 82) (cachedGrid 15 82) base15_82 &&
      basicTree 15 82 base15_82) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_82 : Prepared 15 82 := Or.inr ⟨base15_82,init15_82⟩
def base15_83 : Nat := baseWord 15 83
theorem init15_83 : initialOK (boxAt 15 83) (cachedGrid 15 83) base15_83 = true ∧
    basicTree 15 83 base15_83 = true := by
  have h : (initialOK (boxAt 15 83) (cachedGrid 15 83) base15_83 &&
      basicTree 15 83 base15_83) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_83 : Prepared 15 83 := Or.inr ⟨base15_83,init15_83⟩
def base15_84 : Nat := baseWord 15 84
theorem init15_84 : initialOK (boxAt 15 84) (cachedGrid 15 84) base15_84 = true ∧
    basicTree 15 84 base15_84 = true := by
  have h : (initialOK (boxAt 15 84) (cachedGrid 15 84) base15_84 &&
      basicTree 15 84 base15_84) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_84 : Prepared 15 84 := Or.inr ⟨base15_84,init15_84⟩
def base15_85 : Nat := baseWord 15 85
theorem init15_85 : initialOK (boxAt 15 85) (cachedGrid 15 85) base15_85 = true ∧
    basicTree 15 85 base15_85 = true := by
  have h : (initialOK (boxAt 15 85) (cachedGrid 15 85) base15_85 &&
      basicTree 15 85 base15_85) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_85 : Prepared 15 85 := Or.inr ⟨base15_85,init15_85⟩
def base15_86 : Nat := baseWord 15 86
theorem init15_86 : initialOK (boxAt 15 86) (cachedGrid 15 86) base15_86 = true ∧
    basicTree 15 86 base15_86 = true := by
  have h : (initialOK (boxAt 15 86) (cachedGrid 15 86) base15_86 &&
      basicTree 15 86 base15_86) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_86 : Prepared 15 86 := Or.inr ⟨base15_86,init15_86⟩
def base15_87 : Nat := baseWord 15 87
theorem init15_87 : initialOK (boxAt 15 87) (cachedGrid 15 87) base15_87 = true ∧
    basicTree 15 87 base15_87 = true := by
  have h : (initialOK (boxAt 15 87) (cachedGrid 15 87) base15_87 &&
      basicTree 15 87 base15_87) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_87 : Prepared 15 87 := Or.inr ⟨base15_87,init15_87⟩
def base15_88 : Nat := baseWord 15 88
theorem init15_88 : initialOK (boxAt 15 88) (cachedGrid 15 88) base15_88 = true ∧
    basicTree 15 88 base15_88 = true := by
  have h : (initialOK (boxAt 15 88) (cachedGrid 15 88) base15_88 &&
      basicTree 15 88 base15_88) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_88 : Prepared 15 88 := Or.inr ⟨base15_88,init15_88⟩
def base15_89 : Nat := baseWord 15 89
theorem init15_89 : initialOK (boxAt 15 89) (cachedGrid 15 89) base15_89 = true ∧
    basicTree 15 89 base15_89 = true := by
  have h : (initialOK (boxAt 15 89) (cachedGrid 15 89) base15_89 &&
      basicTree 15 89 base15_89) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_89 : Prepared 15 89 := Or.inr ⟨base15_89,init15_89⟩
def base15_90 : Nat := baseWord 15 90
theorem init15_90 : initialOK (boxAt 15 90) (cachedGrid 15 90) base15_90 = true ∧
    basicTree 15 90 base15_90 = true := by
  have h : (initialOK (boxAt 15 90) (cachedGrid 15 90) base15_90 &&
      basicTree 15 90 base15_90) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_90 : Prepared 15 90 := Or.inr ⟨base15_90,init15_90⟩
def base15_91 : Nat := baseWord 15 91
theorem init15_91 : initialOK (boxAt 15 91) (cachedGrid 15 91) base15_91 = true ∧
    basicTree 15 91 base15_91 = true := by
  have h : (initialOK (boxAt 15 91) (cachedGrid 15 91) base15_91 &&
      basicTree 15 91 base15_91) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_91 : Prepared 15 91 := Or.inr ⟨base15_91,init15_91⟩
def base15_92 : Nat := baseWord 15 92
theorem init15_92 : initialOK (boxAt 15 92) (cachedGrid 15 92) base15_92 = true ∧
    basicTree 15 92 base15_92 = true := by
  have h : (initialOK (boxAt 15 92) (cachedGrid 15 92) base15_92 &&
      basicTree 15 92 base15_92) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_92 : Prepared 15 92 := Or.inr ⟨base15_92,init15_92⟩
def base15_93 : Nat := baseWord 15 93
theorem init15_93 : initialOK (boxAt 15 93) (cachedGrid 15 93) base15_93 = true ∧
    basicTree 15 93 base15_93 = true := by
  have h : (initialOK (boxAt 15 93) (cachedGrid 15 93) base15_93 &&
      basicTree 15 93 base15_93) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_93 : Prepared 15 93 := Or.inr ⟨base15_93,init15_93⟩
def base15_94 : Nat := baseWord 15 94
theorem init15_94 : initialOK (boxAt 15 94) (cachedGrid 15 94) base15_94 = true ∧
    basicTree 15 94 base15_94 = true := by
  have h : (initialOK (boxAt 15 94) (cachedGrid 15 94) base15_94 &&
      basicTree 15 94 base15_94) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_94 : Prepared 15 94 := Or.inr ⟨base15_94,init15_94⟩
def base15_95 : Nat := baseWord 15 95
theorem init15_95 : initialOK (boxAt 15 95) (cachedGrid 15 95) base15_95 = true ∧
    basicTree 15 95 base15_95 = true := by
  have h : (initialOK (boxAt 15 95) (cachedGrid 15 95) base15_95 &&
      basicTree 15 95 base15_95) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_95 : Prepared 15 95 := Or.inr ⟨base15_95,init15_95⟩

end Stage8Universal.D512
