import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base18_80 : Nat := baseWord 18 80
theorem init18_80 : initialOK (boxAt 18 80) (cachedGrid 18 80) base18_80 = true ∧
    basicTree 18 80 base18_80 = true := by
  have h : (initialOK (boxAt 18 80) (cachedGrid 18 80) base18_80 &&
      basicTree 18 80 base18_80) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_80 : Prepared 18 80 := Or.inr ⟨base18_80,init18_80⟩
def base18_81 : Nat := baseWord 18 81
theorem init18_81 : initialOK (boxAt 18 81) (cachedGrid 18 81) base18_81 = true ∧
    basicTree 18 81 base18_81 = true := by
  have h : (initialOK (boxAt 18 81) (cachedGrid 18 81) base18_81 &&
      basicTree 18 81 base18_81) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_81 : Prepared 18 81 := Or.inr ⟨base18_81,init18_81⟩
def base18_82 : Nat := baseWord 18 82
theorem init18_82 : initialOK (boxAt 18 82) (cachedGrid 18 82) base18_82 = true ∧
    basicTree 18 82 base18_82 = true := by
  have h : (initialOK (boxAt 18 82) (cachedGrid 18 82) base18_82 &&
      basicTree 18 82 base18_82) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_82 : Prepared 18 82 := Or.inr ⟨base18_82,init18_82⟩
def base18_83 : Nat := baseWord 18 83
theorem init18_83 : initialOK (boxAt 18 83) (cachedGrid 18 83) base18_83 = true ∧
    basicTree 18 83 base18_83 = true := by
  have h : (initialOK (boxAt 18 83) (cachedGrid 18 83) base18_83 &&
      basicTree 18 83 base18_83) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_83 : Prepared 18 83 := Or.inr ⟨base18_83,init18_83⟩
def base18_84 : Nat := baseWord 18 84
theorem init18_84 : initialOK (boxAt 18 84) (cachedGrid 18 84) base18_84 = true ∧
    basicTree 18 84 base18_84 = true := by
  have h : (initialOK (boxAt 18 84) (cachedGrid 18 84) base18_84 &&
      basicTree 18 84 base18_84) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_84 : Prepared 18 84 := Or.inr ⟨base18_84,init18_84⟩
def base18_85 : Nat := baseWord 18 85
theorem init18_85 : initialOK (boxAt 18 85) (cachedGrid 18 85) base18_85 = true ∧
    basicTree 18 85 base18_85 = true := by
  have h : (initialOK (boxAt 18 85) (cachedGrid 18 85) base18_85 &&
      basicTree 18 85 base18_85) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_85 : Prepared 18 85 := Or.inr ⟨base18_85,init18_85⟩
def base18_86 : Nat := baseWord 18 86
theorem init18_86 : initialOK (boxAt 18 86) (cachedGrid 18 86) base18_86 = true ∧
    basicTree 18 86 base18_86 = true := by
  have h : (initialOK (boxAt 18 86) (cachedGrid 18 86) base18_86 &&
      basicTree 18 86 base18_86) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_86 : Prepared 18 86 := Or.inr ⟨base18_86,init18_86⟩
def base18_87 : Nat := baseWord 18 87
theorem init18_87 : initialOK (boxAt 18 87) (cachedGrid 18 87) base18_87 = true ∧
    basicTree 18 87 base18_87 = true := by
  have h : (initialOK (boxAt 18 87) (cachedGrid 18 87) base18_87 &&
      basicTree 18 87 base18_87) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_87 : Prepared 18 87 := Or.inr ⟨base18_87,init18_87⟩
def base18_88 : Nat := baseWord 18 88
theorem init18_88 : initialOK (boxAt 18 88) (cachedGrid 18 88) base18_88 = true ∧
    basicTree 18 88 base18_88 = true := by
  have h : (initialOK (boxAt 18 88) (cachedGrid 18 88) base18_88 &&
      basicTree 18 88 base18_88) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_88 : Prepared 18 88 := Or.inr ⟨base18_88,init18_88⟩
def base18_89 : Nat := baseWord 18 89
theorem init18_89 : initialOK (boxAt 18 89) (cachedGrid 18 89) base18_89 = true ∧
    basicTree 18 89 base18_89 = true := by
  have h : (initialOK (boxAt 18 89) (cachedGrid 18 89) base18_89 &&
      basicTree 18 89 base18_89) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_89 : Prepared 18 89 := Or.inr ⟨base18_89,init18_89⟩
def base18_90 : Nat := baseWord 18 90
theorem init18_90 : initialOK (boxAt 18 90) (cachedGrid 18 90) base18_90 = true ∧
    basicTree 18 90 base18_90 = true := by
  have h : (initialOK (boxAt 18 90) (cachedGrid 18 90) base18_90 &&
      basicTree 18 90 base18_90) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_90 : Prepared 18 90 := Or.inr ⟨base18_90,init18_90⟩
def base18_91 : Nat := baseWord 18 91
theorem init18_91 : initialOK (boxAt 18 91) (cachedGrid 18 91) base18_91 = true ∧
    basicTree 18 91 base18_91 = true := by
  have h : (initialOK (boxAt 18 91) (cachedGrid 18 91) base18_91 &&
      basicTree 18 91 base18_91) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_91 : Prepared 18 91 := Or.inr ⟨base18_91,init18_91⟩
def base18_92 : Nat := baseWord 18 92
theorem init18_92 : initialOK (boxAt 18 92) (cachedGrid 18 92) base18_92 = true ∧
    basicTree 18 92 base18_92 = true := by
  have h : (initialOK (boxAt 18 92) (cachedGrid 18 92) base18_92 &&
      basicTree 18 92 base18_92) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_92 : Prepared 18 92 := Or.inr ⟨base18_92,init18_92⟩
def base18_93 : Nat := baseWord 18 93
theorem init18_93 : initialOK (boxAt 18 93) (cachedGrid 18 93) base18_93 = true ∧
    basicTree 18 93 base18_93 = true := by
  have h : (initialOK (boxAt 18 93) (cachedGrid 18 93) base18_93 &&
      basicTree 18 93 base18_93) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_93 : Prepared 18 93 := Or.inr ⟨base18_93,init18_93⟩
def base18_94 : Nat := baseWord 18 94
theorem init18_94 : initialOK (boxAt 18 94) (cachedGrid 18 94) base18_94 = true ∧
    basicTree 18 94 base18_94 = true := by
  have h : (initialOK (boxAt 18 94) (cachedGrid 18 94) base18_94 &&
      basicTree 18 94 base18_94) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_94 : Prepared 18 94 := Or.inr ⟨base18_94,init18_94⟩
def base18_95 : Nat := baseWord 18 95
theorem init18_95 : initialOK (boxAt 18 95) (cachedGrid 18 95) base18_95 = true ∧
    basicTree 18 95 base18_95 = true := by
  have h : (initialOK (boxAt 18 95) (cachedGrid 18 95) base18_95 &&
      basicTree 18 95 base18_95) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_95 : Prepared 18 95 := Or.inr ⟨base18_95,init18_95⟩

end Stage8Universal.D512
