import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_80 : Nat := baseWord 3 80
theorem init3_80 : initialOK (boxAt 3 80) (cachedGrid 3 80) base3_80 = true ∧
    basicTree 3 80 base3_80 = true := by
  have h : (initialOK (boxAt 3 80) (cachedGrid 3 80) base3_80 &&
      basicTree 3 80 base3_80) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_80 : Prepared 3 80 := Or.inr ⟨base3_80,init3_80⟩
def base3_81 : Nat := baseWord 3 81
theorem init3_81 : initialOK (boxAt 3 81) (cachedGrid 3 81) base3_81 = true ∧
    basicTree 3 81 base3_81 = true := by
  have h : (initialOK (boxAt 3 81) (cachedGrid 3 81) base3_81 &&
      basicTree 3 81 base3_81) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_81 : Prepared 3 81 := Or.inr ⟨base3_81,init3_81⟩
def base3_82 : Nat := baseWord 3 82
theorem init3_82 : initialOK (boxAt 3 82) (cachedGrid 3 82) base3_82 = true ∧
    basicTree 3 82 base3_82 = true := by
  have h : (initialOK (boxAt 3 82) (cachedGrid 3 82) base3_82 &&
      basicTree 3 82 base3_82) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_82 : Prepared 3 82 := Or.inr ⟨base3_82,init3_82⟩
def base3_83 : Nat := baseWord 3 83
theorem init3_83 : initialOK (boxAt 3 83) (cachedGrid 3 83) base3_83 = true ∧
    basicTree 3 83 base3_83 = true := by
  have h : (initialOK (boxAt 3 83) (cachedGrid 3 83) base3_83 &&
      basicTree 3 83 base3_83) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_83 : Prepared 3 83 := Or.inr ⟨base3_83,init3_83⟩
def base3_84 : Nat := baseWord 3 84
theorem init3_84 : initialOK (boxAt 3 84) (cachedGrid 3 84) base3_84 = true ∧
    basicTree 3 84 base3_84 = true := by
  have h : (initialOK (boxAt 3 84) (cachedGrid 3 84) base3_84 &&
      basicTree 3 84 base3_84) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_84 : Prepared 3 84 := Or.inr ⟨base3_84,init3_84⟩
def base3_85 : Nat := baseWord 3 85
theorem init3_85 : initialOK (boxAt 3 85) (cachedGrid 3 85) base3_85 = true ∧
    basicTree 3 85 base3_85 = true := by
  have h : (initialOK (boxAt 3 85) (cachedGrid 3 85) base3_85 &&
      basicTree 3 85 base3_85) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_85 : Prepared 3 85 := Or.inr ⟨base3_85,init3_85⟩
def base3_86 : Nat := baseWord 3 86
theorem init3_86 : initialOK (boxAt 3 86) (cachedGrid 3 86) base3_86 = true ∧
    basicTree 3 86 base3_86 = true := by
  have h : (initialOK (boxAt 3 86) (cachedGrid 3 86) base3_86 &&
      basicTree 3 86 base3_86) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_86 : Prepared 3 86 := Or.inr ⟨base3_86,init3_86⟩
def base3_87 : Nat := baseWord 3 87
theorem init3_87 : initialOK (boxAt 3 87) (cachedGrid 3 87) base3_87 = true ∧
    basicTree 3 87 base3_87 = true := by
  have h : (initialOK (boxAt 3 87) (cachedGrid 3 87) base3_87 &&
      basicTree 3 87 base3_87) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_87 : Prepared 3 87 := Or.inr ⟨base3_87,init3_87⟩
def base3_88 : Nat := baseWord 3 88
theorem init3_88 : initialOK (boxAt 3 88) (cachedGrid 3 88) base3_88 = true ∧
    basicTree 3 88 base3_88 = true := by
  have h : (initialOK (boxAt 3 88) (cachedGrid 3 88) base3_88 &&
      basicTree 3 88 base3_88) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_88 : Prepared 3 88 := Or.inr ⟨base3_88,init3_88⟩
def base3_89 : Nat := baseWord 3 89
theorem init3_89 : initialOK (boxAt 3 89) (cachedGrid 3 89) base3_89 = true ∧
    basicTree 3 89 base3_89 = true := by
  have h : (initialOK (boxAt 3 89) (cachedGrid 3 89) base3_89 &&
      basicTree 3 89 base3_89) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_89 : Prepared 3 89 := Or.inr ⟨base3_89,init3_89⟩
def base3_90 : Nat := baseWord 3 90
theorem init3_90 : initialOK (boxAt 3 90) (cachedGrid 3 90) base3_90 = true ∧
    basicTree 3 90 base3_90 = true := by
  have h : (initialOK (boxAt 3 90) (cachedGrid 3 90) base3_90 &&
      basicTree 3 90 base3_90) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_90 : Prepared 3 90 := Or.inr ⟨base3_90,init3_90⟩
def base3_91 : Nat := baseWord 3 91
theorem init3_91 : initialOK (boxAt 3 91) (cachedGrid 3 91) base3_91 = true ∧
    basicTree 3 91 base3_91 = true := by
  have h : (initialOK (boxAt 3 91) (cachedGrid 3 91) base3_91 &&
      basicTree 3 91 base3_91) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_91 : Prepared 3 91 := Or.inr ⟨base3_91,init3_91⟩
def base3_92 : Nat := baseWord 3 92
theorem init3_92 : initialOK (boxAt 3 92) (cachedGrid 3 92) base3_92 = true ∧
    basicTree 3 92 base3_92 = true := by
  have h : (initialOK (boxAt 3 92) (cachedGrid 3 92) base3_92 &&
      basicTree 3 92 base3_92) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_92 : Prepared 3 92 := Or.inr ⟨base3_92,init3_92⟩
def base3_93 : Nat := baseWord 3 93
theorem init3_93 : initialOK (boxAt 3 93) (cachedGrid 3 93) base3_93 = true ∧
    basicTree 3 93 base3_93 = true := by
  have h : (initialOK (boxAt 3 93) (cachedGrid 3 93) base3_93 &&
      basicTree 3 93 base3_93) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_93 : Prepared 3 93 := Or.inr ⟨base3_93,init3_93⟩
def base3_94 : Nat := baseWord 3 94
theorem init3_94 : initialOK (boxAt 3 94) (cachedGrid 3 94) base3_94 = true ∧
    basicTree 3 94 base3_94 = true := by
  have h : (initialOK (boxAt 3 94) (cachedGrid 3 94) base3_94 &&
      basicTree 3 94 base3_94) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_94 : Prepared 3 94 := Or.inr ⟨base3_94,init3_94⟩
def base3_95 : Nat := baseWord 3 95
theorem init3_95 : initialOK (boxAt 3 95) (cachedGrid 3 95) base3_95 = true ∧
    basicTree 3 95 base3_95 = true := by
  have h : (initialOK (boxAt 3 95) (cachedGrid 3 95) base3_95 &&
      basicTree 3 95 base3_95) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_95 : Prepared 3 95 := Or.inr ⟨base3_95,init3_95⟩

end Stage8Universal.D512
