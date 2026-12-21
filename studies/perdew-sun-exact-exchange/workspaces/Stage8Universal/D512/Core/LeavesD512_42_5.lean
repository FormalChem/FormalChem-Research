import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base42_80 : Nat := baseWord 42 80
theorem init42_80 : initialOK (boxAt 42 80) (cachedGrid 42 80) base42_80 = true ∧
    basicTree 42 80 base42_80 = true := by
  have h : (initialOK (boxAt 42 80) (cachedGrid 42 80) base42_80 &&
      basicTree 42 80 base42_80) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_80 : Prepared 42 80 := Or.inr ⟨base42_80,init42_80⟩
def base42_81 : Nat := baseWord 42 81
theorem init42_81 : initialOK (boxAt 42 81) (cachedGrid 42 81) base42_81 = true ∧
    basicTree 42 81 base42_81 = true := by
  have h : (initialOK (boxAt 42 81) (cachedGrid 42 81) base42_81 &&
      basicTree 42 81 base42_81) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_81 : Prepared 42 81 := Or.inr ⟨base42_81,init42_81⟩
def base42_82 : Nat := baseWord 42 82
theorem init42_82 : initialOK (boxAt 42 82) (cachedGrid 42 82) base42_82 = true ∧
    basicTree 42 82 base42_82 = true := by
  have h : (initialOK (boxAt 42 82) (cachedGrid 42 82) base42_82 &&
      basicTree 42 82 base42_82) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_82 : Prepared 42 82 := Or.inr ⟨base42_82,init42_82⟩
def base42_83 : Nat := baseWord 42 83
theorem init42_83 : initialOK (boxAt 42 83) (cachedGrid 42 83) base42_83 = true ∧
    basicTree 42 83 base42_83 = true := by
  have h : (initialOK (boxAt 42 83) (cachedGrid 42 83) base42_83 &&
      basicTree 42 83 base42_83) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_83 : Prepared 42 83 := Or.inr ⟨base42_83,init42_83⟩
def base42_84 : Nat := baseWord 42 84
theorem init42_84 : initialOK (boxAt 42 84) (cachedGrid 42 84) base42_84 = true ∧
    basicTree 42 84 base42_84 = true := by
  have h : (initialOK (boxAt 42 84) (cachedGrid 42 84) base42_84 &&
      basicTree 42 84 base42_84) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_84 : Prepared 42 84 := Or.inr ⟨base42_84,init42_84⟩
def base42_85 : Nat := baseWord 42 85
theorem init42_85 : initialOK (boxAt 42 85) (cachedGrid 42 85) base42_85 = true ∧
    basicTree 42 85 base42_85 = true := by
  have h : (initialOK (boxAt 42 85) (cachedGrid 42 85) base42_85 &&
      basicTree 42 85 base42_85) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_85 : Prepared 42 85 := Or.inr ⟨base42_85,init42_85⟩
def base42_86 : Nat := baseWord 42 86
theorem init42_86 : initialOK (boxAt 42 86) (cachedGrid 42 86) base42_86 = true ∧
    basicTree 42 86 base42_86 = true := by
  have h : (initialOK (boxAt 42 86) (cachedGrid 42 86) base42_86 &&
      basicTree 42 86 base42_86) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_86 : Prepared 42 86 := Or.inr ⟨base42_86,init42_86⟩
def base42_87 : Nat := baseWord 42 87
theorem init42_87 : initialOK (boxAt 42 87) (cachedGrid 42 87) base42_87 = true ∧
    basicTree 42 87 base42_87 = true := by
  have h : (initialOK (boxAt 42 87) (cachedGrid 42 87) base42_87 &&
      basicTree 42 87 base42_87) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_87 : Prepared 42 87 := Or.inr ⟨base42_87,init42_87⟩
def base42_88 : Nat := baseWord 42 88
theorem init42_88 : initialOK (boxAt 42 88) (cachedGrid 42 88) base42_88 = true ∧
    basicTree 42 88 base42_88 = true := by
  have h : (initialOK (boxAt 42 88) (cachedGrid 42 88) base42_88 &&
      basicTree 42 88 base42_88) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_88 : Prepared 42 88 := Or.inr ⟨base42_88,init42_88⟩
def base42_89 : Nat := baseWord 42 89
theorem init42_89 : initialOK (boxAt 42 89) (cachedGrid 42 89) base42_89 = true ∧
    basicTree 42 89 base42_89 = true := by
  have h : (initialOK (boxAt 42 89) (cachedGrid 42 89) base42_89 &&
      basicTree 42 89 base42_89) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_89 : Prepared 42 89 := Or.inr ⟨base42_89,init42_89⟩
def base42_90 : Nat := baseWord 42 90
theorem init42_90 : initialOK (boxAt 42 90) (cachedGrid 42 90) base42_90 = true ∧
    basicTree 42 90 base42_90 = true := by
  have h : (initialOK (boxAt 42 90) (cachedGrid 42 90) base42_90 &&
      basicTree 42 90 base42_90) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_90 : Prepared 42 90 := Or.inr ⟨base42_90,init42_90⟩
def base42_91 : Nat := baseWord 42 91
theorem init42_91 : initialOK (boxAt 42 91) (cachedGrid 42 91) base42_91 = true ∧
    basicTree 42 91 base42_91 = true := by
  have h : (initialOK (boxAt 42 91) (cachedGrid 42 91) base42_91 &&
      basicTree 42 91 base42_91) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_91 : Prepared 42 91 := Or.inr ⟨base42_91,init42_91⟩
def base42_92 : Nat := baseWord 42 92
theorem init42_92 : initialOK (boxAt 42 92) (cachedGrid 42 92) base42_92 = true ∧
    basicTree 42 92 base42_92 = true := by
  have h : (initialOK (boxAt 42 92) (cachedGrid 42 92) base42_92 &&
      basicTree 42 92 base42_92) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_92 : Prepared 42 92 := Or.inr ⟨base42_92,init42_92⟩
def base42_93 : Nat := baseWord 42 93
theorem init42_93 : initialOK (boxAt 42 93) (cachedGrid 42 93) base42_93 = true ∧
    basicTree 42 93 base42_93 = true := by
  have h : (initialOK (boxAt 42 93) (cachedGrid 42 93) base42_93 &&
      basicTree 42 93 base42_93) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_93 : Prepared 42 93 := Or.inr ⟨base42_93,init42_93⟩
def base42_94 : Nat := baseWord 42 94
theorem init42_94 : initialOK (boxAt 42 94) (cachedGrid 42 94) base42_94 = true ∧
    basicTree 42 94 base42_94 = true := by
  have h : (initialOK (boxAt 42 94) (cachedGrid 42 94) base42_94 &&
      basicTree 42 94 base42_94) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_94 : Prepared 42 94 := Or.inr ⟨base42_94,init42_94⟩
def base42_95 : Nat := baseWord 42 95
theorem init42_95 : initialOK (boxAt 42 95) (cachedGrid 42 95) base42_95 = true ∧
    basicTree 42 95 base42_95 = true := by
  have h : (initialOK (boxAt 42 95) (cachedGrid 42 95) base42_95 &&
      basicTree 42 95 base42_95) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_95 : Prepared 42 95 := Or.inr ⟨base42_95,init42_95⟩

end Stage8Universal.D512
