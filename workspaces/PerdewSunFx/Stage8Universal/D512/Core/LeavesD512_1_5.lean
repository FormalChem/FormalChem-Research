import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_80 : Nat := baseWord 1 80
theorem init1_80 : initialOK (boxAt 1 80) (cachedGrid 1 80) base1_80 = true ∧
    basicTree 1 80 base1_80 = true := by
  have h : (initialOK (boxAt 1 80) (cachedGrid 1 80) base1_80 &&
      basicTree 1 80 base1_80) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_80 : Prepared 1 80 := Or.inr ⟨base1_80,init1_80⟩
def base1_81 : Nat := baseWord 1 81
theorem init1_81 : initialOK (boxAt 1 81) (cachedGrid 1 81) base1_81 = true ∧
    basicTree 1 81 base1_81 = true := by
  have h : (initialOK (boxAt 1 81) (cachedGrid 1 81) base1_81 &&
      basicTree 1 81 base1_81) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_81 : Prepared 1 81 := Or.inr ⟨base1_81,init1_81⟩
def base1_82 : Nat := baseWord 1 82
theorem init1_82 : initialOK (boxAt 1 82) (cachedGrid 1 82) base1_82 = true ∧
    basicTree 1 82 base1_82 = true := by
  have h : (initialOK (boxAt 1 82) (cachedGrid 1 82) base1_82 &&
      basicTree 1 82 base1_82) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_82 : Prepared 1 82 := Or.inr ⟨base1_82,init1_82⟩
def base1_83 : Nat := baseWord 1 83
theorem init1_83 : initialOK (boxAt 1 83) (cachedGrid 1 83) base1_83 = true ∧
    basicTree 1 83 base1_83 = true := by
  have h : (initialOK (boxAt 1 83) (cachedGrid 1 83) base1_83 &&
      basicTree 1 83 base1_83) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_83 : Prepared 1 83 := Or.inr ⟨base1_83,init1_83⟩
def base1_84 : Nat := baseWord 1 84
theorem init1_84 : initialOK (boxAt 1 84) (cachedGrid 1 84) base1_84 = true ∧
    basicTree 1 84 base1_84 = true := by
  have h : (initialOK (boxAt 1 84) (cachedGrid 1 84) base1_84 &&
      basicTree 1 84 base1_84) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_84 : Prepared 1 84 := Or.inr ⟨base1_84,init1_84⟩
def base1_85 : Nat := baseWord 1 85
theorem init1_85 : initialOK (boxAt 1 85) (cachedGrid 1 85) base1_85 = true ∧
    basicTree 1 85 base1_85 = true := by
  have h : (initialOK (boxAt 1 85) (cachedGrid 1 85) base1_85 &&
      basicTree 1 85 base1_85) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_85 : Prepared 1 85 := Or.inr ⟨base1_85,init1_85⟩
def base1_86 : Nat := baseWord 1 86
theorem init1_86 : initialOK (boxAt 1 86) (cachedGrid 1 86) base1_86 = true ∧
    basicTree 1 86 base1_86 = true := by
  have h : (initialOK (boxAt 1 86) (cachedGrid 1 86) base1_86 &&
      basicTree 1 86 base1_86) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_86 : Prepared 1 86 := Or.inr ⟨base1_86,init1_86⟩
def base1_87 : Nat := baseWord 1 87
theorem init1_87 : initialOK (boxAt 1 87) (cachedGrid 1 87) base1_87 = true ∧
    basicTree 1 87 base1_87 = true := by
  have h : (initialOK (boxAt 1 87) (cachedGrid 1 87) base1_87 &&
      basicTree 1 87 base1_87) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_87 : Prepared 1 87 := Or.inr ⟨base1_87,init1_87⟩
def base1_88 : Nat := baseWord 1 88
theorem init1_88 : initialOK (boxAt 1 88) (cachedGrid 1 88) base1_88 = true ∧
    basicTree 1 88 base1_88 = true := by
  have h : (initialOK (boxAt 1 88) (cachedGrid 1 88) base1_88 &&
      basicTree 1 88 base1_88) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_88 : Prepared 1 88 := Or.inr ⟨base1_88,init1_88⟩
def base1_89 : Nat := baseWord 1 89
theorem init1_89 : initialOK (boxAt 1 89) (cachedGrid 1 89) base1_89 = true ∧
    basicTree 1 89 base1_89 = true := by
  have h : (initialOK (boxAt 1 89) (cachedGrid 1 89) base1_89 &&
      basicTree 1 89 base1_89) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_89 : Prepared 1 89 := Or.inr ⟨base1_89,init1_89⟩
def base1_90 : Nat := baseWord 1 90
theorem init1_90 : initialOK (boxAt 1 90) (cachedGrid 1 90) base1_90 = true ∧
    basicTree 1 90 base1_90 = true := by
  have h : (initialOK (boxAt 1 90) (cachedGrid 1 90) base1_90 &&
      basicTree 1 90 base1_90) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_90 : Prepared 1 90 := Or.inr ⟨base1_90,init1_90⟩
def base1_91 : Nat := baseWord 1 91
theorem init1_91 : initialOK (boxAt 1 91) (cachedGrid 1 91) base1_91 = true ∧
    basicTree 1 91 base1_91 = true := by
  have h : (initialOK (boxAt 1 91) (cachedGrid 1 91) base1_91 &&
      basicTree 1 91 base1_91) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_91 : Prepared 1 91 := Or.inr ⟨base1_91,init1_91⟩
def base1_92 : Nat := baseWord 1 92
theorem init1_92 : initialOK (boxAt 1 92) (cachedGrid 1 92) base1_92 = true ∧
    basicTree 1 92 base1_92 = true := by
  have h : (initialOK (boxAt 1 92) (cachedGrid 1 92) base1_92 &&
      basicTree 1 92 base1_92) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_92 : Prepared 1 92 := Or.inr ⟨base1_92,init1_92⟩
def base1_93 : Nat := baseWord 1 93
theorem init1_93 : initialOK (boxAt 1 93) (cachedGrid 1 93) base1_93 = true ∧
    basicTree 1 93 base1_93 = true := by
  have h : (initialOK (boxAt 1 93) (cachedGrid 1 93) base1_93 &&
      basicTree 1 93 base1_93) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_93 : Prepared 1 93 := Or.inr ⟨base1_93,init1_93⟩
def base1_94 : Nat := baseWord 1 94
theorem init1_94 : initialOK (boxAt 1 94) (cachedGrid 1 94) base1_94 = true ∧
    basicTree 1 94 base1_94 = true := by
  have h : (initialOK (boxAt 1 94) (cachedGrid 1 94) base1_94 &&
      basicTree 1 94 base1_94) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_94 : Prepared 1 94 := Or.inr ⟨base1_94,init1_94⟩
def base1_95 : Nat := baseWord 1 95
theorem init1_95 : initialOK (boxAt 1 95) (cachedGrid 1 95) base1_95 = true ∧
    basicTree 1 95 base1_95 = true := by
  have h : (initialOK (boxAt 1 95) (cachedGrid 1 95) base1_95 &&
      basicTree 1 95 base1_95) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_95 : Prepared 1 95 := Or.inr ⟨base1_95,init1_95⟩

end Stage8Universal.D512
