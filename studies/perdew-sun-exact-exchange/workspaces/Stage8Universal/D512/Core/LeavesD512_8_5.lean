import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_80 : Nat := baseWord 8 80
theorem init8_80 : initialOK (boxAt 8 80) (cachedGrid 8 80) base8_80 = true ∧
    basicTree 8 80 base8_80 = true := by
  have h : (initialOK (boxAt 8 80) (cachedGrid 8 80) base8_80 &&
      basicTree 8 80 base8_80) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_80 : Prepared 8 80 := Or.inr ⟨base8_80,init8_80⟩
def base8_81 : Nat := baseWord 8 81
theorem init8_81 : initialOK (boxAt 8 81) (cachedGrid 8 81) base8_81 = true ∧
    basicTree 8 81 base8_81 = true := by
  have h : (initialOK (boxAt 8 81) (cachedGrid 8 81) base8_81 &&
      basicTree 8 81 base8_81) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_81 : Prepared 8 81 := Or.inr ⟨base8_81,init8_81⟩
def base8_82 : Nat := baseWord 8 82
theorem init8_82 : initialOK (boxAt 8 82) (cachedGrid 8 82) base8_82 = true ∧
    basicTree 8 82 base8_82 = true := by
  have h : (initialOK (boxAt 8 82) (cachedGrid 8 82) base8_82 &&
      basicTree 8 82 base8_82) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_82 : Prepared 8 82 := Or.inr ⟨base8_82,init8_82⟩
def base8_83 : Nat := baseWord 8 83
theorem init8_83 : initialOK (boxAt 8 83) (cachedGrid 8 83) base8_83 = true ∧
    basicTree 8 83 base8_83 = true := by
  have h : (initialOK (boxAt 8 83) (cachedGrid 8 83) base8_83 &&
      basicTree 8 83 base8_83) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_83 : Prepared 8 83 := Or.inr ⟨base8_83,init8_83⟩
def base8_84 : Nat := baseWord 8 84
theorem init8_84 : initialOK (boxAt 8 84) (cachedGrid 8 84) base8_84 = true ∧
    basicTree 8 84 base8_84 = true := by
  have h : (initialOK (boxAt 8 84) (cachedGrid 8 84) base8_84 &&
      basicTree 8 84 base8_84) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_84 : Prepared 8 84 := Or.inr ⟨base8_84,init8_84⟩
def base8_85 : Nat := baseWord 8 85
theorem init8_85 : initialOK (boxAt 8 85) (cachedGrid 8 85) base8_85 = true ∧
    basicTree 8 85 base8_85 = true := by
  have h : (initialOK (boxAt 8 85) (cachedGrid 8 85) base8_85 &&
      basicTree 8 85 base8_85) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_85 : Prepared 8 85 := Or.inr ⟨base8_85,init8_85⟩
def base8_86 : Nat := baseWord 8 86
theorem init8_86 : initialOK (boxAt 8 86) (cachedGrid 8 86) base8_86 = true ∧
    basicTree 8 86 base8_86 = true := by
  have h : (initialOK (boxAt 8 86) (cachedGrid 8 86) base8_86 &&
      basicTree 8 86 base8_86) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_86 : Prepared 8 86 := Or.inr ⟨base8_86,init8_86⟩
def base8_87 : Nat := baseWord 8 87
theorem init8_87 : initialOK (boxAt 8 87) (cachedGrid 8 87) base8_87 = true ∧
    basicTree 8 87 base8_87 = true := by
  have h : (initialOK (boxAt 8 87) (cachedGrid 8 87) base8_87 &&
      basicTree 8 87 base8_87) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_87 : Prepared 8 87 := Or.inr ⟨base8_87,init8_87⟩
def base8_88 : Nat := baseWord 8 88
theorem init8_88 : initialOK (boxAt 8 88) (cachedGrid 8 88) base8_88 = true ∧
    basicTree 8 88 base8_88 = true := by
  have h : (initialOK (boxAt 8 88) (cachedGrid 8 88) base8_88 &&
      basicTree 8 88 base8_88) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_88 : Prepared 8 88 := Or.inr ⟨base8_88,init8_88⟩
def base8_89 : Nat := baseWord 8 89
theorem init8_89 : initialOK (boxAt 8 89) (cachedGrid 8 89) base8_89 = true ∧
    basicTree 8 89 base8_89 = true := by
  have h : (initialOK (boxAt 8 89) (cachedGrid 8 89) base8_89 &&
      basicTree 8 89 base8_89) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_89 : Prepared 8 89 := Or.inr ⟨base8_89,init8_89⟩
def base8_90 : Nat := baseWord 8 90
theorem init8_90 : initialOK (boxAt 8 90) (cachedGrid 8 90) base8_90 = true ∧
    basicTree 8 90 base8_90 = true := by
  have h : (initialOK (boxAt 8 90) (cachedGrid 8 90) base8_90 &&
      basicTree 8 90 base8_90) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_90 : Prepared 8 90 := Or.inr ⟨base8_90,init8_90⟩
def base8_91 : Nat := baseWord 8 91
theorem init8_91 : initialOK (boxAt 8 91) (cachedGrid 8 91) base8_91 = true ∧
    basicTree 8 91 base8_91 = true := by
  have h : (initialOK (boxAt 8 91) (cachedGrid 8 91) base8_91 &&
      basicTree 8 91 base8_91) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_91 : Prepared 8 91 := Or.inr ⟨base8_91,init8_91⟩
def base8_92 : Nat := baseWord 8 92
theorem init8_92 : initialOK (boxAt 8 92) (cachedGrid 8 92) base8_92 = true ∧
    basicTree 8 92 base8_92 = true := by
  have h : (initialOK (boxAt 8 92) (cachedGrid 8 92) base8_92 &&
      basicTree 8 92 base8_92) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_92 : Prepared 8 92 := Or.inr ⟨base8_92,init8_92⟩
def base8_93 : Nat := baseWord 8 93
theorem init8_93 : initialOK (boxAt 8 93) (cachedGrid 8 93) base8_93 = true ∧
    basicTree 8 93 base8_93 = true := by
  have h : (initialOK (boxAt 8 93) (cachedGrid 8 93) base8_93 &&
      basicTree 8 93 base8_93) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_93 : Prepared 8 93 := Or.inr ⟨base8_93,init8_93⟩
def base8_94 : Nat := baseWord 8 94
theorem init8_94 : initialOK (boxAt 8 94) (cachedGrid 8 94) base8_94 = true ∧
    basicTree 8 94 base8_94 = true := by
  have h : (initialOK (boxAt 8 94) (cachedGrid 8 94) base8_94 &&
      basicTree 8 94 base8_94) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_94 : Prepared 8 94 := Or.inr ⟨base8_94,init8_94⟩
def base8_95 : Nat := baseWord 8 95
theorem init8_95 : initialOK (boxAt 8 95) (cachedGrid 8 95) base8_95 = true ∧
    basicTree 8 95 base8_95 = true := by
  have h : (initialOK (boxAt 8 95) (cachedGrid 8 95) base8_95 &&
      basicTree 8 95 base8_95) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_95 : Prepared 8 95 := Or.inr ⟨base8_95,init8_95⟩

end Stage8Universal.D512
