import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base38_80 : Nat := baseWord 38 80
theorem init38_80 : initialOK (boxAt 38 80) (cachedGrid 38 80) base38_80 = true ∧
    basicTree 38 80 base38_80 = true := by
  have h : (initialOK (boxAt 38 80) (cachedGrid 38 80) base38_80 &&
      basicTree 38 80 base38_80) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_80 : Prepared 38 80 := Or.inr ⟨base38_80,init38_80⟩
def base38_81 : Nat := baseWord 38 81
theorem init38_81 : initialOK (boxAt 38 81) (cachedGrid 38 81) base38_81 = true ∧
    basicTree 38 81 base38_81 = true := by
  have h : (initialOK (boxAt 38 81) (cachedGrid 38 81) base38_81 &&
      basicTree 38 81 base38_81) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_81 : Prepared 38 81 := Or.inr ⟨base38_81,init38_81⟩
def base38_82 : Nat := baseWord 38 82
theorem init38_82 : initialOK (boxAt 38 82) (cachedGrid 38 82) base38_82 = true ∧
    basicTree 38 82 base38_82 = true := by
  have h : (initialOK (boxAt 38 82) (cachedGrid 38 82) base38_82 &&
      basicTree 38 82 base38_82) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_82 : Prepared 38 82 := Or.inr ⟨base38_82,init38_82⟩
def base38_83 : Nat := baseWord 38 83
theorem init38_83 : initialOK (boxAt 38 83) (cachedGrid 38 83) base38_83 = true ∧
    basicTree 38 83 base38_83 = true := by
  have h : (initialOK (boxAt 38 83) (cachedGrid 38 83) base38_83 &&
      basicTree 38 83 base38_83) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_83 : Prepared 38 83 := Or.inr ⟨base38_83,init38_83⟩
def base38_84 : Nat := baseWord 38 84
theorem init38_84 : initialOK (boxAt 38 84) (cachedGrid 38 84) base38_84 = true ∧
    basicTree 38 84 base38_84 = true := by
  have h : (initialOK (boxAt 38 84) (cachedGrid 38 84) base38_84 &&
      basicTree 38 84 base38_84) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_84 : Prepared 38 84 := Or.inr ⟨base38_84,init38_84⟩
def base38_85 : Nat := baseWord 38 85
theorem init38_85 : initialOK (boxAt 38 85) (cachedGrid 38 85) base38_85 = true ∧
    basicTree 38 85 base38_85 = true := by
  have h : (initialOK (boxAt 38 85) (cachedGrid 38 85) base38_85 &&
      basicTree 38 85 base38_85) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_85 : Prepared 38 85 := Or.inr ⟨base38_85,init38_85⟩
def base38_86 : Nat := baseWord 38 86
theorem init38_86 : initialOK (boxAt 38 86) (cachedGrid 38 86) base38_86 = true ∧
    basicTree 38 86 base38_86 = true := by
  have h : (initialOK (boxAt 38 86) (cachedGrid 38 86) base38_86 &&
      basicTree 38 86 base38_86) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_86 : Prepared 38 86 := Or.inr ⟨base38_86,init38_86⟩
def base38_87 : Nat := baseWord 38 87
theorem init38_87 : initialOK (boxAt 38 87) (cachedGrid 38 87) base38_87 = true ∧
    basicTree 38 87 base38_87 = true := by
  have h : (initialOK (boxAt 38 87) (cachedGrid 38 87) base38_87 &&
      basicTree 38 87 base38_87) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_87 : Prepared 38 87 := Or.inr ⟨base38_87,init38_87⟩
def base38_88 : Nat := baseWord 38 88
theorem init38_88 : initialOK (boxAt 38 88) (cachedGrid 38 88) base38_88 = true ∧
    basicTree 38 88 base38_88 = true := by
  have h : (initialOK (boxAt 38 88) (cachedGrid 38 88) base38_88 &&
      basicTree 38 88 base38_88) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_88 : Prepared 38 88 := Or.inr ⟨base38_88,init38_88⟩
def base38_89 : Nat := baseWord 38 89
theorem init38_89 : initialOK (boxAt 38 89) (cachedGrid 38 89) base38_89 = true ∧
    basicTree 38 89 base38_89 = true := by
  have h : (initialOK (boxAt 38 89) (cachedGrid 38 89) base38_89 &&
      basicTree 38 89 base38_89) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_89 : Prepared 38 89 := Or.inr ⟨base38_89,init38_89⟩
def base38_90 : Nat := baseWord 38 90
theorem init38_90 : initialOK (boxAt 38 90) (cachedGrid 38 90) base38_90 = true ∧
    basicTree 38 90 base38_90 = true := by
  have h : (initialOK (boxAt 38 90) (cachedGrid 38 90) base38_90 &&
      basicTree 38 90 base38_90) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_90 : Prepared 38 90 := Or.inr ⟨base38_90,init38_90⟩
def base38_91 : Nat := baseWord 38 91
theorem init38_91 : initialOK (boxAt 38 91) (cachedGrid 38 91) base38_91 = true ∧
    basicTree 38 91 base38_91 = true := by
  have h : (initialOK (boxAt 38 91) (cachedGrid 38 91) base38_91 &&
      basicTree 38 91 base38_91) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_91 : Prepared 38 91 := Or.inr ⟨base38_91,init38_91⟩
def base38_92 : Nat := baseWord 38 92
theorem init38_92 : initialOK (boxAt 38 92) (cachedGrid 38 92) base38_92 = true ∧
    basicTree 38 92 base38_92 = true := by
  have h : (initialOK (boxAt 38 92) (cachedGrid 38 92) base38_92 &&
      basicTree 38 92 base38_92) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_92 : Prepared 38 92 := Or.inr ⟨base38_92,init38_92⟩
def base38_93 : Nat := baseWord 38 93
theorem init38_93 : initialOK (boxAt 38 93) (cachedGrid 38 93) base38_93 = true ∧
    basicTree 38 93 base38_93 = true := by
  have h : (initialOK (boxAt 38 93) (cachedGrid 38 93) base38_93 &&
      basicTree 38 93 base38_93) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_93 : Prepared 38 93 := Or.inr ⟨base38_93,init38_93⟩
def base38_94 : Nat := baseWord 38 94
theorem init38_94 : initialOK (boxAt 38 94) (cachedGrid 38 94) base38_94 = true ∧
    basicTree 38 94 base38_94 = true := by
  have h : (initialOK (boxAt 38 94) (cachedGrid 38 94) base38_94 &&
      basicTree 38 94 base38_94) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_94 : Prepared 38 94 := Or.inr ⟨base38_94,init38_94⟩
def base38_95 : Nat := baseWord 38 95
theorem init38_95 : initialOK (boxAt 38 95) (cachedGrid 38 95) base38_95 = true ∧
    basicTree 38 95 base38_95 = true := by
  have h : (initialOK (boxAt 38 95) (cachedGrid 38 95) base38_95 &&
      basicTree 38 95 base38_95) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_95 : Prepared 38 95 := Or.inr ⟨base38_95,init38_95⟩

end Stage8Universal.D512
