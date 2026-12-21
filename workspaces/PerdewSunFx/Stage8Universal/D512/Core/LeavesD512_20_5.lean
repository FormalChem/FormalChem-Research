import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base20_80 : Nat := baseWord 20 80
theorem init20_80 : initialOK (boxAt 20 80) (cachedGrid 20 80) base20_80 = true ∧
    basicTree 20 80 base20_80 = true := by
  have h : (initialOK (boxAt 20 80) (cachedGrid 20 80) base20_80 &&
      basicTree 20 80 base20_80) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_80 : Prepared 20 80 := Or.inr ⟨base20_80,init20_80⟩
def base20_81 : Nat := baseWord 20 81
theorem init20_81 : initialOK (boxAt 20 81) (cachedGrid 20 81) base20_81 = true ∧
    basicTree 20 81 base20_81 = true := by
  have h : (initialOK (boxAt 20 81) (cachedGrid 20 81) base20_81 &&
      basicTree 20 81 base20_81) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_81 : Prepared 20 81 := Or.inr ⟨base20_81,init20_81⟩
def base20_82 : Nat := baseWord 20 82
theorem init20_82 : initialOK (boxAt 20 82) (cachedGrid 20 82) base20_82 = true ∧
    basicTree 20 82 base20_82 = true := by
  have h : (initialOK (boxAt 20 82) (cachedGrid 20 82) base20_82 &&
      basicTree 20 82 base20_82) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_82 : Prepared 20 82 := Or.inr ⟨base20_82,init20_82⟩
def base20_83 : Nat := baseWord 20 83
theorem init20_83 : initialOK (boxAt 20 83) (cachedGrid 20 83) base20_83 = true ∧
    basicTree 20 83 base20_83 = true := by
  have h : (initialOK (boxAt 20 83) (cachedGrid 20 83) base20_83 &&
      basicTree 20 83 base20_83) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_83 : Prepared 20 83 := Or.inr ⟨base20_83,init20_83⟩
def base20_84 : Nat := baseWord 20 84
theorem init20_84 : initialOK (boxAt 20 84) (cachedGrid 20 84) base20_84 = true ∧
    basicTree 20 84 base20_84 = true := by
  have h : (initialOK (boxAt 20 84) (cachedGrid 20 84) base20_84 &&
      basicTree 20 84 base20_84) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_84 : Prepared 20 84 := Or.inr ⟨base20_84,init20_84⟩
def base20_85 : Nat := baseWord 20 85
theorem init20_85 : initialOK (boxAt 20 85) (cachedGrid 20 85) base20_85 = true ∧
    basicTree 20 85 base20_85 = true := by
  have h : (initialOK (boxAt 20 85) (cachedGrid 20 85) base20_85 &&
      basicTree 20 85 base20_85) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_85 : Prepared 20 85 := Or.inr ⟨base20_85,init20_85⟩
def base20_86 : Nat := baseWord 20 86
theorem init20_86 : initialOK (boxAt 20 86) (cachedGrid 20 86) base20_86 = true ∧
    basicTree 20 86 base20_86 = true := by
  have h : (initialOK (boxAt 20 86) (cachedGrid 20 86) base20_86 &&
      basicTree 20 86 base20_86) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_86 : Prepared 20 86 := Or.inr ⟨base20_86,init20_86⟩
def base20_87 : Nat := baseWord 20 87
theorem init20_87 : initialOK (boxAt 20 87) (cachedGrid 20 87) base20_87 = true ∧
    basicTree 20 87 base20_87 = true := by
  have h : (initialOK (boxAt 20 87) (cachedGrid 20 87) base20_87 &&
      basicTree 20 87 base20_87) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_87 : Prepared 20 87 := Or.inr ⟨base20_87,init20_87⟩
def base20_88 : Nat := baseWord 20 88
theorem init20_88 : initialOK (boxAt 20 88) (cachedGrid 20 88) base20_88 = true ∧
    basicTree 20 88 base20_88 = true := by
  have h : (initialOK (boxAt 20 88) (cachedGrid 20 88) base20_88 &&
      basicTree 20 88 base20_88) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_88 : Prepared 20 88 := Or.inr ⟨base20_88,init20_88⟩
def base20_89 : Nat := baseWord 20 89
theorem init20_89 : initialOK (boxAt 20 89) (cachedGrid 20 89) base20_89 = true ∧
    basicTree 20 89 base20_89 = true := by
  have h : (initialOK (boxAt 20 89) (cachedGrid 20 89) base20_89 &&
      basicTree 20 89 base20_89) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_89 : Prepared 20 89 := Or.inr ⟨base20_89,init20_89⟩
def base20_90 : Nat := baseWord 20 90
theorem init20_90 : initialOK (boxAt 20 90) (cachedGrid 20 90) base20_90 = true ∧
    basicTree 20 90 base20_90 = true := by
  have h : (initialOK (boxAt 20 90) (cachedGrid 20 90) base20_90 &&
      basicTree 20 90 base20_90) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_90 : Prepared 20 90 := Or.inr ⟨base20_90,init20_90⟩
def base20_91 : Nat := baseWord 20 91
theorem init20_91 : initialOK (boxAt 20 91) (cachedGrid 20 91) base20_91 = true ∧
    basicTree 20 91 base20_91 = true := by
  have h : (initialOK (boxAt 20 91) (cachedGrid 20 91) base20_91 &&
      basicTree 20 91 base20_91) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_91 : Prepared 20 91 := Or.inr ⟨base20_91,init20_91⟩
def base20_92 : Nat := baseWord 20 92
theorem init20_92 : initialOK (boxAt 20 92) (cachedGrid 20 92) base20_92 = true ∧
    basicTree 20 92 base20_92 = true := by
  have h : (initialOK (boxAt 20 92) (cachedGrid 20 92) base20_92 &&
      basicTree 20 92 base20_92) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_92 : Prepared 20 92 := Or.inr ⟨base20_92,init20_92⟩
def base20_93 : Nat := baseWord 20 93
theorem init20_93 : initialOK (boxAt 20 93) (cachedGrid 20 93) base20_93 = true ∧
    basicTree 20 93 base20_93 = true := by
  have h : (initialOK (boxAt 20 93) (cachedGrid 20 93) base20_93 &&
      basicTree 20 93 base20_93) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_93 : Prepared 20 93 := Or.inr ⟨base20_93,init20_93⟩
def base20_94 : Nat := baseWord 20 94
theorem init20_94 : initialOK (boxAt 20 94) (cachedGrid 20 94) base20_94 = true ∧
    basicTree 20 94 base20_94 = true := by
  have h : (initialOK (boxAt 20 94) (cachedGrid 20 94) base20_94 &&
      basicTree 20 94 base20_94) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_94 : Prepared 20 94 := Or.inr ⟨base20_94,init20_94⟩
def base20_95 : Nat := baseWord 20 95
theorem init20_95 : initialOK (boxAt 20 95) (cachedGrid 20 95) base20_95 = true ∧
    basicTree 20 95 base20_95 = true := by
  have h : (initialOK (boxAt 20 95) (cachedGrid 20 95) base20_95 &&
      basicTree 20 95 base20_95) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_95 : Prepared 20 95 := Or.inr ⟨base20_95,init20_95⟩

end Stage8Universal.D512
