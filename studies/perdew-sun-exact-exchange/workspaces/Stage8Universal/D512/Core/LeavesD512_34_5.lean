import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base34_80 : Nat := baseWord 34 80
theorem init34_80 : initialOK (boxAt 34 80) (cachedGrid 34 80) base34_80 = true ∧
    basicTree 34 80 base34_80 = true := by
  have h : (initialOK (boxAt 34 80) (cachedGrid 34 80) base34_80 &&
      basicTree 34 80 base34_80) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_80 : Prepared 34 80 := Or.inr ⟨base34_80,init34_80⟩
def base34_81 : Nat := baseWord 34 81
theorem init34_81 : initialOK (boxAt 34 81) (cachedGrid 34 81) base34_81 = true ∧
    basicTree 34 81 base34_81 = true := by
  have h : (initialOK (boxAt 34 81) (cachedGrid 34 81) base34_81 &&
      basicTree 34 81 base34_81) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_81 : Prepared 34 81 := Or.inr ⟨base34_81,init34_81⟩
def base34_82 : Nat := baseWord 34 82
theorem init34_82 : initialOK (boxAt 34 82) (cachedGrid 34 82) base34_82 = true ∧
    basicTree 34 82 base34_82 = true := by
  have h : (initialOK (boxAt 34 82) (cachedGrid 34 82) base34_82 &&
      basicTree 34 82 base34_82) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_82 : Prepared 34 82 := Or.inr ⟨base34_82,init34_82⟩
def base34_83 : Nat := baseWord 34 83
theorem init34_83 : initialOK (boxAt 34 83) (cachedGrid 34 83) base34_83 = true ∧
    basicTree 34 83 base34_83 = true := by
  have h : (initialOK (boxAt 34 83) (cachedGrid 34 83) base34_83 &&
      basicTree 34 83 base34_83) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_83 : Prepared 34 83 := Or.inr ⟨base34_83,init34_83⟩
def base34_84 : Nat := baseWord 34 84
theorem init34_84 : initialOK (boxAt 34 84) (cachedGrid 34 84) base34_84 = true ∧
    basicTree 34 84 base34_84 = true := by
  have h : (initialOK (boxAt 34 84) (cachedGrid 34 84) base34_84 &&
      basicTree 34 84 base34_84) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_84 : Prepared 34 84 := Or.inr ⟨base34_84,init34_84⟩
def base34_85 : Nat := baseWord 34 85
theorem init34_85 : initialOK (boxAt 34 85) (cachedGrid 34 85) base34_85 = true ∧
    basicTree 34 85 base34_85 = true := by
  have h : (initialOK (boxAt 34 85) (cachedGrid 34 85) base34_85 &&
      basicTree 34 85 base34_85) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_85 : Prepared 34 85 := Or.inr ⟨base34_85,init34_85⟩
def base34_86 : Nat := baseWord 34 86
theorem init34_86 : initialOK (boxAt 34 86) (cachedGrid 34 86) base34_86 = true ∧
    basicTree 34 86 base34_86 = true := by
  have h : (initialOK (boxAt 34 86) (cachedGrid 34 86) base34_86 &&
      basicTree 34 86 base34_86) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_86 : Prepared 34 86 := Or.inr ⟨base34_86,init34_86⟩
def base34_87 : Nat := baseWord 34 87
theorem init34_87 : initialOK (boxAt 34 87) (cachedGrid 34 87) base34_87 = true ∧
    basicTree 34 87 base34_87 = true := by
  have h : (initialOK (boxAt 34 87) (cachedGrid 34 87) base34_87 &&
      basicTree 34 87 base34_87) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_87 : Prepared 34 87 := Or.inr ⟨base34_87,init34_87⟩
def base34_88 : Nat := baseWord 34 88
theorem init34_88 : initialOK (boxAt 34 88) (cachedGrid 34 88) base34_88 = true ∧
    basicTree 34 88 base34_88 = true := by
  have h : (initialOK (boxAt 34 88) (cachedGrid 34 88) base34_88 &&
      basicTree 34 88 base34_88) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_88 : Prepared 34 88 := Or.inr ⟨base34_88,init34_88⟩
def base34_89 : Nat := baseWord 34 89
theorem init34_89 : initialOK (boxAt 34 89) (cachedGrid 34 89) base34_89 = true ∧
    basicTree 34 89 base34_89 = true := by
  have h : (initialOK (boxAt 34 89) (cachedGrid 34 89) base34_89 &&
      basicTree 34 89 base34_89) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_89 : Prepared 34 89 := Or.inr ⟨base34_89,init34_89⟩
def base34_90 : Nat := baseWord 34 90
theorem init34_90 : initialOK (boxAt 34 90) (cachedGrid 34 90) base34_90 = true ∧
    basicTree 34 90 base34_90 = true := by
  have h : (initialOK (boxAt 34 90) (cachedGrid 34 90) base34_90 &&
      basicTree 34 90 base34_90) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_90 : Prepared 34 90 := Or.inr ⟨base34_90,init34_90⟩
def base34_91 : Nat := baseWord 34 91
theorem init34_91 : initialOK (boxAt 34 91) (cachedGrid 34 91) base34_91 = true ∧
    basicTree 34 91 base34_91 = true := by
  have h : (initialOK (boxAt 34 91) (cachedGrid 34 91) base34_91 &&
      basicTree 34 91 base34_91) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_91 : Prepared 34 91 := Or.inr ⟨base34_91,init34_91⟩
def base34_92 : Nat := baseWord 34 92
theorem init34_92 : initialOK (boxAt 34 92) (cachedGrid 34 92) base34_92 = true ∧
    basicTree 34 92 base34_92 = true := by
  have h : (initialOK (boxAt 34 92) (cachedGrid 34 92) base34_92 &&
      basicTree 34 92 base34_92) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_92 : Prepared 34 92 := Or.inr ⟨base34_92,init34_92⟩
def base34_93 : Nat := baseWord 34 93
theorem init34_93 : initialOK (boxAt 34 93) (cachedGrid 34 93) base34_93 = true ∧
    basicTree 34 93 base34_93 = true := by
  have h : (initialOK (boxAt 34 93) (cachedGrid 34 93) base34_93 &&
      basicTree 34 93 base34_93) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_93 : Prepared 34 93 := Or.inr ⟨base34_93,init34_93⟩
def base34_94 : Nat := baseWord 34 94
theorem init34_94 : initialOK (boxAt 34 94) (cachedGrid 34 94) base34_94 = true ∧
    basicTree 34 94 base34_94 = true := by
  have h : (initialOK (boxAt 34 94) (cachedGrid 34 94) base34_94 &&
      basicTree 34 94 base34_94) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_94 : Prepared 34 94 := Or.inr ⟨base34_94,init34_94⟩
def base34_95 : Nat := baseWord 34 95
theorem init34_95 : initialOK (boxAt 34 95) (cachedGrid 34 95) base34_95 = true ∧
    basicTree 34 95 base34_95 = true := by
  have h : (initialOK (boxAt 34 95) (cachedGrid 34 95) base34_95 &&
      basicTree 34 95 base34_95) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_95 : Prepared 34 95 := Or.inr ⟨base34_95,init34_95⟩

end Stage8Universal.D512
