import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base21_80 : Nat := baseWord 21 80
theorem init21_80 : initialOK (boxAt 21 80) (cachedGrid 21 80) base21_80 = true ∧
    basicTree 21 80 base21_80 = true := by
  have h : (initialOK (boxAt 21 80) (cachedGrid 21 80) base21_80 &&
      basicTree 21 80 base21_80) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_80 : Prepared 21 80 := Or.inr ⟨base21_80,init21_80⟩
def base21_81 : Nat := baseWord 21 81
theorem init21_81 : initialOK (boxAt 21 81) (cachedGrid 21 81) base21_81 = true ∧
    basicTree 21 81 base21_81 = true := by
  have h : (initialOK (boxAt 21 81) (cachedGrid 21 81) base21_81 &&
      basicTree 21 81 base21_81) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_81 : Prepared 21 81 := Or.inr ⟨base21_81,init21_81⟩
def base21_82 : Nat := baseWord 21 82
theorem init21_82 : initialOK (boxAt 21 82) (cachedGrid 21 82) base21_82 = true ∧
    basicTree 21 82 base21_82 = true := by
  have h : (initialOK (boxAt 21 82) (cachedGrid 21 82) base21_82 &&
      basicTree 21 82 base21_82) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_82 : Prepared 21 82 := Or.inr ⟨base21_82,init21_82⟩
def base21_83 : Nat := baseWord 21 83
theorem init21_83 : initialOK (boxAt 21 83) (cachedGrid 21 83) base21_83 = true ∧
    basicTree 21 83 base21_83 = true := by
  have h : (initialOK (boxAt 21 83) (cachedGrid 21 83) base21_83 &&
      basicTree 21 83 base21_83) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_83 : Prepared 21 83 := Or.inr ⟨base21_83,init21_83⟩
def base21_84 : Nat := baseWord 21 84
theorem init21_84 : initialOK (boxAt 21 84) (cachedGrid 21 84) base21_84 = true ∧
    basicTree 21 84 base21_84 = true := by
  have h : (initialOK (boxAt 21 84) (cachedGrid 21 84) base21_84 &&
      basicTree 21 84 base21_84) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_84 : Prepared 21 84 := Or.inr ⟨base21_84,init21_84⟩
def base21_85 : Nat := baseWord 21 85
theorem init21_85 : initialOK (boxAt 21 85) (cachedGrid 21 85) base21_85 = true ∧
    basicTree 21 85 base21_85 = true := by
  have h : (initialOK (boxAt 21 85) (cachedGrid 21 85) base21_85 &&
      basicTree 21 85 base21_85) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_85 : Prepared 21 85 := Or.inr ⟨base21_85,init21_85⟩
def base21_86 : Nat := baseWord 21 86
theorem init21_86 : initialOK (boxAt 21 86) (cachedGrid 21 86) base21_86 = true ∧
    basicTree 21 86 base21_86 = true := by
  have h : (initialOK (boxAt 21 86) (cachedGrid 21 86) base21_86 &&
      basicTree 21 86 base21_86) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_86 : Prepared 21 86 := Or.inr ⟨base21_86,init21_86⟩
def base21_87 : Nat := baseWord 21 87
theorem init21_87 : initialOK (boxAt 21 87) (cachedGrid 21 87) base21_87 = true ∧
    basicTree 21 87 base21_87 = true := by
  have h : (initialOK (boxAt 21 87) (cachedGrid 21 87) base21_87 &&
      basicTree 21 87 base21_87) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_87 : Prepared 21 87 := Or.inr ⟨base21_87,init21_87⟩
def base21_88 : Nat := baseWord 21 88
theorem init21_88 : initialOK (boxAt 21 88) (cachedGrid 21 88) base21_88 = true ∧
    basicTree 21 88 base21_88 = true := by
  have h : (initialOK (boxAt 21 88) (cachedGrid 21 88) base21_88 &&
      basicTree 21 88 base21_88) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_88 : Prepared 21 88 := Or.inr ⟨base21_88,init21_88⟩
def base21_89 : Nat := baseWord 21 89
theorem init21_89 : initialOK (boxAt 21 89) (cachedGrid 21 89) base21_89 = true ∧
    basicTree 21 89 base21_89 = true := by
  have h : (initialOK (boxAt 21 89) (cachedGrid 21 89) base21_89 &&
      basicTree 21 89 base21_89) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_89 : Prepared 21 89 := Or.inr ⟨base21_89,init21_89⟩
def base21_90 : Nat := baseWord 21 90
theorem init21_90 : initialOK (boxAt 21 90) (cachedGrid 21 90) base21_90 = true ∧
    basicTree 21 90 base21_90 = true := by
  have h : (initialOK (boxAt 21 90) (cachedGrid 21 90) base21_90 &&
      basicTree 21 90 base21_90) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_90 : Prepared 21 90 := Or.inr ⟨base21_90,init21_90⟩
def base21_91 : Nat := baseWord 21 91
theorem init21_91 : initialOK (boxAt 21 91) (cachedGrid 21 91) base21_91 = true ∧
    basicTree 21 91 base21_91 = true := by
  have h : (initialOK (boxAt 21 91) (cachedGrid 21 91) base21_91 &&
      basicTree 21 91 base21_91) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_91 : Prepared 21 91 := Or.inr ⟨base21_91,init21_91⟩
def base21_92 : Nat := baseWord 21 92
theorem init21_92 : initialOK (boxAt 21 92) (cachedGrid 21 92) base21_92 = true ∧
    basicTree 21 92 base21_92 = true := by
  have h : (initialOK (boxAt 21 92) (cachedGrid 21 92) base21_92 &&
      basicTree 21 92 base21_92) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_92 : Prepared 21 92 := Or.inr ⟨base21_92,init21_92⟩
def base21_93 : Nat := baseWord 21 93
theorem init21_93 : initialOK (boxAt 21 93) (cachedGrid 21 93) base21_93 = true ∧
    basicTree 21 93 base21_93 = true := by
  have h : (initialOK (boxAt 21 93) (cachedGrid 21 93) base21_93 &&
      basicTree 21 93 base21_93) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_93 : Prepared 21 93 := Or.inr ⟨base21_93,init21_93⟩
def base21_94 : Nat := baseWord 21 94
theorem init21_94 : initialOK (boxAt 21 94) (cachedGrid 21 94) base21_94 = true ∧
    basicTree 21 94 base21_94 = true := by
  have h : (initialOK (boxAt 21 94) (cachedGrid 21 94) base21_94 &&
      basicTree 21 94 base21_94) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_94 : Prepared 21 94 := Or.inr ⟨base21_94,init21_94⟩
def base21_95 : Nat := baseWord 21 95
theorem init21_95 : initialOK (boxAt 21 95) (cachedGrid 21 95) base21_95 = true ∧
    basicTree 21 95 base21_95 = true := by
  have h : (initialOK (boxAt 21 95) (cachedGrid 21 95) base21_95 &&
      basicTree 21 95 base21_95) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_95 : Prepared 21 95 := Or.inr ⟨base21_95,init21_95⟩

end Stage8Universal.D512
