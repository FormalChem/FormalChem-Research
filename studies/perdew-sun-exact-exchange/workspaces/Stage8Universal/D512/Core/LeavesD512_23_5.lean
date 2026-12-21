import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base23_80 : Nat := baseWord 23 80
theorem init23_80 : initialOK (boxAt 23 80) (cachedGrid 23 80) base23_80 = true ∧
    basicTree 23 80 base23_80 = true := by
  have h : (initialOK (boxAt 23 80) (cachedGrid 23 80) base23_80 &&
      basicTree 23 80 base23_80) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_80 : Prepared 23 80 := Or.inr ⟨base23_80,init23_80⟩
def base23_81 : Nat := baseWord 23 81
theorem init23_81 : initialOK (boxAt 23 81) (cachedGrid 23 81) base23_81 = true ∧
    basicTree 23 81 base23_81 = true := by
  have h : (initialOK (boxAt 23 81) (cachedGrid 23 81) base23_81 &&
      basicTree 23 81 base23_81) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_81 : Prepared 23 81 := Or.inr ⟨base23_81,init23_81⟩
def base23_82 : Nat := baseWord 23 82
theorem init23_82 : initialOK (boxAt 23 82) (cachedGrid 23 82) base23_82 = true ∧
    basicTree 23 82 base23_82 = true := by
  have h : (initialOK (boxAt 23 82) (cachedGrid 23 82) base23_82 &&
      basicTree 23 82 base23_82) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_82 : Prepared 23 82 := Or.inr ⟨base23_82,init23_82⟩
def base23_83 : Nat := baseWord 23 83
theorem init23_83 : initialOK (boxAt 23 83) (cachedGrid 23 83) base23_83 = true ∧
    basicTree 23 83 base23_83 = true := by
  have h : (initialOK (boxAt 23 83) (cachedGrid 23 83) base23_83 &&
      basicTree 23 83 base23_83) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_83 : Prepared 23 83 := Or.inr ⟨base23_83,init23_83⟩
def base23_84 : Nat := baseWord 23 84
theorem init23_84 : initialOK (boxAt 23 84) (cachedGrid 23 84) base23_84 = true ∧
    basicTree 23 84 base23_84 = true := by
  have h : (initialOK (boxAt 23 84) (cachedGrid 23 84) base23_84 &&
      basicTree 23 84 base23_84) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_84 : Prepared 23 84 := Or.inr ⟨base23_84,init23_84⟩
def base23_85 : Nat := baseWord 23 85
theorem init23_85 : initialOK (boxAt 23 85) (cachedGrid 23 85) base23_85 = true ∧
    basicTree 23 85 base23_85 = true := by
  have h : (initialOK (boxAt 23 85) (cachedGrid 23 85) base23_85 &&
      basicTree 23 85 base23_85) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_85 : Prepared 23 85 := Or.inr ⟨base23_85,init23_85⟩
def base23_86 : Nat := baseWord 23 86
theorem init23_86 : initialOK (boxAt 23 86) (cachedGrid 23 86) base23_86 = true ∧
    basicTree 23 86 base23_86 = true := by
  have h : (initialOK (boxAt 23 86) (cachedGrid 23 86) base23_86 &&
      basicTree 23 86 base23_86) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_86 : Prepared 23 86 := Or.inr ⟨base23_86,init23_86⟩
def base23_87 : Nat := baseWord 23 87
theorem init23_87 : initialOK (boxAt 23 87) (cachedGrid 23 87) base23_87 = true ∧
    basicTree 23 87 base23_87 = true := by
  have h : (initialOK (boxAt 23 87) (cachedGrid 23 87) base23_87 &&
      basicTree 23 87 base23_87) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_87 : Prepared 23 87 := Or.inr ⟨base23_87,init23_87⟩
def base23_88 : Nat := baseWord 23 88
theorem init23_88 : initialOK (boxAt 23 88) (cachedGrid 23 88) base23_88 = true ∧
    basicTree 23 88 base23_88 = true := by
  have h : (initialOK (boxAt 23 88) (cachedGrid 23 88) base23_88 &&
      basicTree 23 88 base23_88) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_88 : Prepared 23 88 := Or.inr ⟨base23_88,init23_88⟩
def base23_89 : Nat := baseWord 23 89
theorem init23_89 : initialOK (boxAt 23 89) (cachedGrid 23 89) base23_89 = true ∧
    basicTree 23 89 base23_89 = true := by
  have h : (initialOK (boxAt 23 89) (cachedGrid 23 89) base23_89 &&
      basicTree 23 89 base23_89) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_89 : Prepared 23 89 := Or.inr ⟨base23_89,init23_89⟩
def base23_90 : Nat := baseWord 23 90
theorem init23_90 : initialOK (boxAt 23 90) (cachedGrid 23 90) base23_90 = true ∧
    basicTree 23 90 base23_90 = true := by
  have h : (initialOK (boxAt 23 90) (cachedGrid 23 90) base23_90 &&
      basicTree 23 90 base23_90) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_90 : Prepared 23 90 := Or.inr ⟨base23_90,init23_90⟩
def base23_91 : Nat := baseWord 23 91
theorem init23_91 : initialOK (boxAt 23 91) (cachedGrid 23 91) base23_91 = true ∧
    basicTree 23 91 base23_91 = true := by
  have h : (initialOK (boxAt 23 91) (cachedGrid 23 91) base23_91 &&
      basicTree 23 91 base23_91) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_91 : Prepared 23 91 := Or.inr ⟨base23_91,init23_91⟩
def base23_92 : Nat := baseWord 23 92
theorem init23_92 : initialOK (boxAt 23 92) (cachedGrid 23 92) base23_92 = true ∧
    basicTree 23 92 base23_92 = true := by
  have h : (initialOK (boxAt 23 92) (cachedGrid 23 92) base23_92 &&
      basicTree 23 92 base23_92) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_92 : Prepared 23 92 := Or.inr ⟨base23_92,init23_92⟩
def base23_93 : Nat := baseWord 23 93
theorem init23_93 : initialOK (boxAt 23 93) (cachedGrid 23 93) base23_93 = true ∧
    basicTree 23 93 base23_93 = true := by
  have h : (initialOK (boxAt 23 93) (cachedGrid 23 93) base23_93 &&
      basicTree 23 93 base23_93) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_93 : Prepared 23 93 := Or.inr ⟨base23_93,init23_93⟩
def base23_94 : Nat := baseWord 23 94
theorem init23_94 : initialOK (boxAt 23 94) (cachedGrid 23 94) base23_94 = true ∧
    basicTree 23 94 base23_94 = true := by
  have h : (initialOK (boxAt 23 94) (cachedGrid 23 94) base23_94 &&
      basicTree 23 94 base23_94) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_94 : Prepared 23 94 := Or.inr ⟨base23_94,init23_94⟩
def base23_95 : Nat := baseWord 23 95
theorem init23_95 : initialOK (boxAt 23 95) (cachedGrid 23 95) base23_95 = true ∧
    basicTree 23 95 base23_95 = true := by
  have h : (initialOK (boxAt 23 95) (cachedGrid 23 95) base23_95 &&
      basicTree 23 95 base23_95) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_95 : Prepared 23 95 := Or.inr ⟨base23_95,init23_95⟩

end Stage8Universal.D512
