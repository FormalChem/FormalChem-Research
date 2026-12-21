import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base31_80 : Nat := baseWord 31 80
theorem init31_80 : initialOK (boxAt 31 80) (cachedGrid 31 80) base31_80 = true ∧
    basicTree 31 80 base31_80 = true := by
  have h : (initialOK (boxAt 31 80) (cachedGrid 31 80) base31_80 &&
      basicTree 31 80 base31_80) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_80 : Prepared 31 80 := Or.inr ⟨base31_80,init31_80⟩
def base31_81 : Nat := baseWord 31 81
theorem init31_81 : initialOK (boxAt 31 81) (cachedGrid 31 81) base31_81 = true ∧
    basicTree 31 81 base31_81 = true := by
  have h : (initialOK (boxAt 31 81) (cachedGrid 31 81) base31_81 &&
      basicTree 31 81 base31_81) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_81 : Prepared 31 81 := Or.inr ⟨base31_81,init31_81⟩
def base31_82 : Nat := baseWord 31 82
theorem init31_82 : initialOK (boxAt 31 82) (cachedGrid 31 82) base31_82 = true ∧
    basicTree 31 82 base31_82 = true := by
  have h : (initialOK (boxAt 31 82) (cachedGrid 31 82) base31_82 &&
      basicTree 31 82 base31_82) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_82 : Prepared 31 82 := Or.inr ⟨base31_82,init31_82⟩
def base31_83 : Nat := baseWord 31 83
theorem init31_83 : initialOK (boxAt 31 83) (cachedGrid 31 83) base31_83 = true ∧
    basicTree 31 83 base31_83 = true := by
  have h : (initialOK (boxAt 31 83) (cachedGrid 31 83) base31_83 &&
      basicTree 31 83 base31_83) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_83 : Prepared 31 83 := Or.inr ⟨base31_83,init31_83⟩
def base31_84 : Nat := baseWord 31 84
theorem init31_84 : initialOK (boxAt 31 84) (cachedGrid 31 84) base31_84 = true ∧
    basicTree 31 84 base31_84 = true := by
  have h : (initialOK (boxAt 31 84) (cachedGrid 31 84) base31_84 &&
      basicTree 31 84 base31_84) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_84 : Prepared 31 84 := Or.inr ⟨base31_84,init31_84⟩
def base31_85 : Nat := baseWord 31 85
theorem init31_85 : initialOK (boxAt 31 85) (cachedGrid 31 85) base31_85 = true ∧
    basicTree 31 85 base31_85 = true := by
  have h : (initialOK (boxAt 31 85) (cachedGrid 31 85) base31_85 &&
      basicTree 31 85 base31_85) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_85 : Prepared 31 85 := Or.inr ⟨base31_85,init31_85⟩
def base31_86 : Nat := baseWord 31 86
theorem init31_86 : initialOK (boxAt 31 86) (cachedGrid 31 86) base31_86 = true ∧
    basicTree 31 86 base31_86 = true := by
  have h : (initialOK (boxAt 31 86) (cachedGrid 31 86) base31_86 &&
      basicTree 31 86 base31_86) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_86 : Prepared 31 86 := Or.inr ⟨base31_86,init31_86⟩
def base31_87 : Nat := baseWord 31 87
theorem init31_87 : initialOK (boxAt 31 87) (cachedGrid 31 87) base31_87 = true ∧
    basicTree 31 87 base31_87 = true := by
  have h : (initialOK (boxAt 31 87) (cachedGrid 31 87) base31_87 &&
      basicTree 31 87 base31_87) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_87 : Prepared 31 87 := Or.inr ⟨base31_87,init31_87⟩
def base31_88 : Nat := baseWord 31 88
theorem init31_88 : initialOK (boxAt 31 88) (cachedGrid 31 88) base31_88 = true ∧
    basicTree 31 88 base31_88 = true := by
  have h : (initialOK (boxAt 31 88) (cachedGrid 31 88) base31_88 &&
      basicTree 31 88 base31_88) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_88 : Prepared 31 88 := Or.inr ⟨base31_88,init31_88⟩
def base31_89 : Nat := baseWord 31 89
theorem init31_89 : initialOK (boxAt 31 89) (cachedGrid 31 89) base31_89 = true ∧
    basicTree 31 89 base31_89 = true := by
  have h : (initialOK (boxAt 31 89) (cachedGrid 31 89) base31_89 &&
      basicTree 31 89 base31_89) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_89 : Prepared 31 89 := Or.inr ⟨base31_89,init31_89⟩
def base31_90 : Nat := baseWord 31 90
theorem init31_90 : initialOK (boxAt 31 90) (cachedGrid 31 90) base31_90 = true ∧
    basicTree 31 90 base31_90 = true := by
  have h : (initialOK (boxAt 31 90) (cachedGrid 31 90) base31_90 &&
      basicTree 31 90 base31_90) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_90 : Prepared 31 90 := Or.inr ⟨base31_90,init31_90⟩
def base31_91 : Nat := baseWord 31 91
theorem init31_91 : initialOK (boxAt 31 91) (cachedGrid 31 91) base31_91 = true ∧
    basicTree 31 91 base31_91 = true := by
  have h : (initialOK (boxAt 31 91) (cachedGrid 31 91) base31_91 &&
      basicTree 31 91 base31_91) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_91 : Prepared 31 91 := Or.inr ⟨base31_91,init31_91⟩
def base31_92 : Nat := baseWord 31 92
theorem init31_92 : initialOK (boxAt 31 92) (cachedGrid 31 92) base31_92 = true ∧
    basicTree 31 92 base31_92 = true := by
  have h : (initialOK (boxAt 31 92) (cachedGrid 31 92) base31_92 &&
      basicTree 31 92 base31_92) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_92 : Prepared 31 92 := Or.inr ⟨base31_92,init31_92⟩
def base31_93 : Nat := baseWord 31 93
theorem init31_93 : initialOK (boxAt 31 93) (cachedGrid 31 93) base31_93 = true ∧
    basicTree 31 93 base31_93 = true := by
  have h : (initialOK (boxAt 31 93) (cachedGrid 31 93) base31_93 &&
      basicTree 31 93 base31_93) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_93 : Prepared 31 93 := Or.inr ⟨base31_93,init31_93⟩
def base31_94 : Nat := baseWord 31 94
theorem init31_94 : initialOK (boxAt 31 94) (cachedGrid 31 94) base31_94 = true ∧
    basicTree 31 94 base31_94 = true := by
  have h : (initialOK (boxAt 31 94) (cachedGrid 31 94) base31_94 &&
      basicTree 31 94 base31_94) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_94 : Prepared 31 94 := Or.inr ⟨base31_94,init31_94⟩
def base31_95 : Nat := baseWord 31 95
theorem init31_95 : initialOK (boxAt 31 95) (cachedGrid 31 95) base31_95 = true ∧
    basicTree 31 95 base31_95 = true := by
  have h : (initialOK (boxAt 31 95) (cachedGrid 31 95) base31_95 &&
      basicTree 31 95 base31_95) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_95 : Prepared 31 95 := Or.inr ⟨base31_95,init31_95⟩

end Stage8Universal.D512
