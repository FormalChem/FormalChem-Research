import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base14_80 : Nat := baseWord 14 80
theorem init14_80 : initialOK (boxAt 14 80) (cachedGrid 14 80) base14_80 = true ∧
    basicTree 14 80 base14_80 = true := by
  have h : (initialOK (boxAt 14 80) (cachedGrid 14 80) base14_80 &&
      basicTree 14 80 base14_80) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_80 : Prepared 14 80 := Or.inr ⟨base14_80,init14_80⟩
def base14_81 : Nat := baseWord 14 81
theorem init14_81 : initialOK (boxAt 14 81) (cachedGrid 14 81) base14_81 = true ∧
    basicTree 14 81 base14_81 = true := by
  have h : (initialOK (boxAt 14 81) (cachedGrid 14 81) base14_81 &&
      basicTree 14 81 base14_81) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_81 : Prepared 14 81 := Or.inr ⟨base14_81,init14_81⟩
def base14_82 : Nat := baseWord 14 82
theorem init14_82 : initialOK (boxAt 14 82) (cachedGrid 14 82) base14_82 = true ∧
    basicTree 14 82 base14_82 = true := by
  have h : (initialOK (boxAt 14 82) (cachedGrid 14 82) base14_82 &&
      basicTree 14 82 base14_82) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_82 : Prepared 14 82 := Or.inr ⟨base14_82,init14_82⟩
def base14_83 : Nat := baseWord 14 83
theorem init14_83 : initialOK (boxAt 14 83) (cachedGrid 14 83) base14_83 = true ∧
    basicTree 14 83 base14_83 = true := by
  have h : (initialOK (boxAt 14 83) (cachedGrid 14 83) base14_83 &&
      basicTree 14 83 base14_83) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_83 : Prepared 14 83 := Or.inr ⟨base14_83,init14_83⟩
def base14_84 : Nat := baseWord 14 84
theorem init14_84 : initialOK (boxAt 14 84) (cachedGrid 14 84) base14_84 = true ∧
    basicTree 14 84 base14_84 = true := by
  have h : (initialOK (boxAt 14 84) (cachedGrid 14 84) base14_84 &&
      basicTree 14 84 base14_84) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_84 : Prepared 14 84 := Or.inr ⟨base14_84,init14_84⟩
def base14_85 : Nat := baseWord 14 85
theorem init14_85 : initialOK (boxAt 14 85) (cachedGrid 14 85) base14_85 = true ∧
    basicTree 14 85 base14_85 = true := by
  have h : (initialOK (boxAt 14 85) (cachedGrid 14 85) base14_85 &&
      basicTree 14 85 base14_85) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_85 : Prepared 14 85 := Or.inr ⟨base14_85,init14_85⟩
def base14_86 : Nat := baseWord 14 86
theorem init14_86 : initialOK (boxAt 14 86) (cachedGrid 14 86) base14_86 = true ∧
    basicTree 14 86 base14_86 = true := by
  have h : (initialOK (boxAt 14 86) (cachedGrid 14 86) base14_86 &&
      basicTree 14 86 base14_86) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_86 : Prepared 14 86 := Or.inr ⟨base14_86,init14_86⟩
def base14_87 : Nat := baseWord 14 87
theorem init14_87 : initialOK (boxAt 14 87) (cachedGrid 14 87) base14_87 = true ∧
    basicTree 14 87 base14_87 = true := by
  have h : (initialOK (boxAt 14 87) (cachedGrid 14 87) base14_87 &&
      basicTree 14 87 base14_87) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_87 : Prepared 14 87 := Or.inr ⟨base14_87,init14_87⟩
def base14_88 : Nat := baseWord 14 88
theorem init14_88 : initialOK (boxAt 14 88) (cachedGrid 14 88) base14_88 = true ∧
    basicTree 14 88 base14_88 = true := by
  have h : (initialOK (boxAt 14 88) (cachedGrid 14 88) base14_88 &&
      basicTree 14 88 base14_88) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_88 : Prepared 14 88 := Or.inr ⟨base14_88,init14_88⟩
def base14_89 : Nat := baseWord 14 89
theorem init14_89 : initialOK (boxAt 14 89) (cachedGrid 14 89) base14_89 = true ∧
    basicTree 14 89 base14_89 = true := by
  have h : (initialOK (boxAt 14 89) (cachedGrid 14 89) base14_89 &&
      basicTree 14 89 base14_89) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_89 : Prepared 14 89 := Or.inr ⟨base14_89,init14_89⟩
def base14_90 : Nat := baseWord 14 90
theorem init14_90 : initialOK (boxAt 14 90) (cachedGrid 14 90) base14_90 = true ∧
    basicTree 14 90 base14_90 = true := by
  have h : (initialOK (boxAt 14 90) (cachedGrid 14 90) base14_90 &&
      basicTree 14 90 base14_90) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_90 : Prepared 14 90 := Or.inr ⟨base14_90,init14_90⟩
def base14_91 : Nat := baseWord 14 91
theorem init14_91 : initialOK (boxAt 14 91) (cachedGrid 14 91) base14_91 = true ∧
    basicTree 14 91 base14_91 = true := by
  have h : (initialOK (boxAt 14 91) (cachedGrid 14 91) base14_91 &&
      basicTree 14 91 base14_91) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_91 : Prepared 14 91 := Or.inr ⟨base14_91,init14_91⟩
def base14_92 : Nat := baseWord 14 92
theorem init14_92 : initialOK (boxAt 14 92) (cachedGrid 14 92) base14_92 = true ∧
    basicTree 14 92 base14_92 = true := by
  have h : (initialOK (boxAt 14 92) (cachedGrid 14 92) base14_92 &&
      basicTree 14 92 base14_92) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_92 : Prepared 14 92 := Or.inr ⟨base14_92,init14_92⟩
def base14_93 : Nat := baseWord 14 93
theorem init14_93 : initialOK (boxAt 14 93) (cachedGrid 14 93) base14_93 = true ∧
    basicTree 14 93 base14_93 = true := by
  have h : (initialOK (boxAt 14 93) (cachedGrid 14 93) base14_93 &&
      basicTree 14 93 base14_93) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_93 : Prepared 14 93 := Or.inr ⟨base14_93,init14_93⟩
def base14_94 : Nat := baseWord 14 94
theorem init14_94 : initialOK (boxAt 14 94) (cachedGrid 14 94) base14_94 = true ∧
    basicTree 14 94 base14_94 = true := by
  have h : (initialOK (boxAt 14 94) (cachedGrid 14 94) base14_94 &&
      basicTree 14 94 base14_94) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_94 : Prepared 14 94 := Or.inr ⟨base14_94,init14_94⟩
def base14_95 : Nat := baseWord 14 95
theorem init14_95 : initialOK (boxAt 14 95) (cachedGrid 14 95) base14_95 = true ∧
    basicTree 14 95 base14_95 = true := by
  have h : (initialOK (boxAt 14 95) (cachedGrid 14 95) base14_95 &&
      basicTree 14 95 base14_95) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_95 : Prepared 14 95 := Or.inr ⟨base14_95,init14_95⟩

end Stage8Universal.D512
