import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base26_80 : Nat := baseWord 26 80
theorem init26_80 : initialOK (boxAt 26 80) (cachedGrid 26 80) base26_80 = true ∧
    basicTree 26 80 base26_80 = true := by
  have h : (initialOK (boxAt 26 80) (cachedGrid 26 80) base26_80 &&
      basicTree 26 80 base26_80) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_80 : Prepared 26 80 := Or.inr ⟨base26_80,init26_80⟩
def base26_81 : Nat := baseWord 26 81
theorem init26_81 : initialOK (boxAt 26 81) (cachedGrid 26 81) base26_81 = true ∧
    basicTree 26 81 base26_81 = true := by
  have h : (initialOK (boxAt 26 81) (cachedGrid 26 81) base26_81 &&
      basicTree 26 81 base26_81) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_81 : Prepared 26 81 := Or.inr ⟨base26_81,init26_81⟩
def base26_82 : Nat := baseWord 26 82
theorem init26_82 : initialOK (boxAt 26 82) (cachedGrid 26 82) base26_82 = true ∧
    basicTree 26 82 base26_82 = true := by
  have h : (initialOK (boxAt 26 82) (cachedGrid 26 82) base26_82 &&
      basicTree 26 82 base26_82) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_82 : Prepared 26 82 := Or.inr ⟨base26_82,init26_82⟩
def base26_83 : Nat := baseWord 26 83
theorem init26_83 : initialOK (boxAt 26 83) (cachedGrid 26 83) base26_83 = true ∧
    basicTree 26 83 base26_83 = true := by
  have h : (initialOK (boxAt 26 83) (cachedGrid 26 83) base26_83 &&
      basicTree 26 83 base26_83) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_83 : Prepared 26 83 := Or.inr ⟨base26_83,init26_83⟩
def base26_84 : Nat := baseWord 26 84
theorem init26_84 : initialOK (boxAt 26 84) (cachedGrid 26 84) base26_84 = true ∧
    basicTree 26 84 base26_84 = true := by
  have h : (initialOK (boxAt 26 84) (cachedGrid 26 84) base26_84 &&
      basicTree 26 84 base26_84) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_84 : Prepared 26 84 := Or.inr ⟨base26_84,init26_84⟩
def base26_85 : Nat := baseWord 26 85
theorem init26_85 : initialOK (boxAt 26 85) (cachedGrid 26 85) base26_85 = true ∧
    basicTree 26 85 base26_85 = true := by
  have h : (initialOK (boxAt 26 85) (cachedGrid 26 85) base26_85 &&
      basicTree 26 85 base26_85) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_85 : Prepared 26 85 := Or.inr ⟨base26_85,init26_85⟩
def base26_86 : Nat := baseWord 26 86
theorem init26_86 : initialOK (boxAt 26 86) (cachedGrid 26 86) base26_86 = true ∧
    basicTree 26 86 base26_86 = true := by
  have h : (initialOK (boxAt 26 86) (cachedGrid 26 86) base26_86 &&
      basicTree 26 86 base26_86) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_86 : Prepared 26 86 := Or.inr ⟨base26_86,init26_86⟩
def base26_87 : Nat := baseWord 26 87
theorem init26_87 : initialOK (boxAt 26 87) (cachedGrid 26 87) base26_87 = true ∧
    basicTree 26 87 base26_87 = true := by
  have h : (initialOK (boxAt 26 87) (cachedGrid 26 87) base26_87 &&
      basicTree 26 87 base26_87) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_87 : Prepared 26 87 := Or.inr ⟨base26_87,init26_87⟩
def base26_88 : Nat := baseWord 26 88
theorem init26_88 : initialOK (boxAt 26 88) (cachedGrid 26 88) base26_88 = true ∧
    basicTree 26 88 base26_88 = true := by
  have h : (initialOK (boxAt 26 88) (cachedGrid 26 88) base26_88 &&
      basicTree 26 88 base26_88) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_88 : Prepared 26 88 := Or.inr ⟨base26_88,init26_88⟩
def base26_89 : Nat := baseWord 26 89
theorem init26_89 : initialOK (boxAt 26 89) (cachedGrid 26 89) base26_89 = true ∧
    basicTree 26 89 base26_89 = true := by
  have h : (initialOK (boxAt 26 89) (cachedGrid 26 89) base26_89 &&
      basicTree 26 89 base26_89) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_89 : Prepared 26 89 := Or.inr ⟨base26_89,init26_89⟩
def base26_90 : Nat := baseWord 26 90
theorem init26_90 : initialOK (boxAt 26 90) (cachedGrid 26 90) base26_90 = true ∧
    basicTree 26 90 base26_90 = true := by
  have h : (initialOK (boxAt 26 90) (cachedGrid 26 90) base26_90 &&
      basicTree 26 90 base26_90) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_90 : Prepared 26 90 := Or.inr ⟨base26_90,init26_90⟩
def base26_91 : Nat := baseWord 26 91
theorem init26_91 : initialOK (boxAt 26 91) (cachedGrid 26 91) base26_91 = true ∧
    basicTree 26 91 base26_91 = true := by
  have h : (initialOK (boxAt 26 91) (cachedGrid 26 91) base26_91 &&
      basicTree 26 91 base26_91) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_91 : Prepared 26 91 := Or.inr ⟨base26_91,init26_91⟩
def base26_92 : Nat := baseWord 26 92
theorem init26_92 : initialOK (boxAt 26 92) (cachedGrid 26 92) base26_92 = true ∧
    basicTree 26 92 base26_92 = true := by
  have h : (initialOK (boxAt 26 92) (cachedGrid 26 92) base26_92 &&
      basicTree 26 92 base26_92) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_92 : Prepared 26 92 := Or.inr ⟨base26_92,init26_92⟩
def base26_93 : Nat := baseWord 26 93
theorem init26_93 : initialOK (boxAt 26 93) (cachedGrid 26 93) base26_93 = true ∧
    basicTree 26 93 base26_93 = true := by
  have h : (initialOK (boxAt 26 93) (cachedGrid 26 93) base26_93 &&
      basicTree 26 93 base26_93) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_93 : Prepared 26 93 := Or.inr ⟨base26_93,init26_93⟩
def base26_94 : Nat := baseWord 26 94
theorem init26_94 : initialOK (boxAt 26 94) (cachedGrid 26 94) base26_94 = true ∧
    basicTree 26 94 base26_94 = true := by
  have h : (initialOK (boxAt 26 94) (cachedGrid 26 94) base26_94 &&
      basicTree 26 94 base26_94) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_94 : Prepared 26 94 := Or.inr ⟨base26_94,init26_94⟩
def base26_95 : Nat := baseWord 26 95
theorem init26_95 : initialOK (boxAt 26 95) (cachedGrid 26 95) base26_95 = true ∧
    basicTree 26 95 base26_95 = true := by
  have h : (initialOK (boxAt 26 95) (cachedGrid 26 95) base26_95 &&
      basicTree 26 95 base26_95) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_95 : Prepared 26 95 := Or.inr ⟨base26_95,init26_95⟩

end Stage8Universal.D512
