import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_80 : Nat := baseWord 10 80
theorem init10_80 : initialOK (boxAt 10 80) (cachedGrid 10 80) base10_80 = true ∧
    basicTree 10 80 base10_80 = true := by
  have h : (initialOK (boxAt 10 80) (cachedGrid 10 80) base10_80 &&
      basicTree 10 80 base10_80) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_80 : Prepared 10 80 := Or.inr ⟨base10_80,init10_80⟩
def base10_81 : Nat := baseWord 10 81
theorem init10_81 : initialOK (boxAt 10 81) (cachedGrid 10 81) base10_81 = true ∧
    basicTree 10 81 base10_81 = true := by
  have h : (initialOK (boxAt 10 81) (cachedGrid 10 81) base10_81 &&
      basicTree 10 81 base10_81) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_81 : Prepared 10 81 := Or.inr ⟨base10_81,init10_81⟩
def base10_82 : Nat := baseWord 10 82
theorem init10_82 : initialOK (boxAt 10 82) (cachedGrid 10 82) base10_82 = true ∧
    basicTree 10 82 base10_82 = true := by
  have h : (initialOK (boxAt 10 82) (cachedGrid 10 82) base10_82 &&
      basicTree 10 82 base10_82) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_82 : Prepared 10 82 := Or.inr ⟨base10_82,init10_82⟩
def base10_83 : Nat := baseWord 10 83
theorem init10_83 : initialOK (boxAt 10 83) (cachedGrid 10 83) base10_83 = true ∧
    basicTree 10 83 base10_83 = true := by
  have h : (initialOK (boxAt 10 83) (cachedGrid 10 83) base10_83 &&
      basicTree 10 83 base10_83) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_83 : Prepared 10 83 := Or.inr ⟨base10_83,init10_83⟩
def base10_84 : Nat := baseWord 10 84
theorem init10_84 : initialOK (boxAt 10 84) (cachedGrid 10 84) base10_84 = true ∧
    basicTree 10 84 base10_84 = true := by
  have h : (initialOK (boxAt 10 84) (cachedGrid 10 84) base10_84 &&
      basicTree 10 84 base10_84) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_84 : Prepared 10 84 := Or.inr ⟨base10_84,init10_84⟩
def base10_85 : Nat := baseWord 10 85
theorem init10_85 : initialOK (boxAt 10 85) (cachedGrid 10 85) base10_85 = true ∧
    basicTree 10 85 base10_85 = true := by
  have h : (initialOK (boxAt 10 85) (cachedGrid 10 85) base10_85 &&
      basicTree 10 85 base10_85) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_85 : Prepared 10 85 := Or.inr ⟨base10_85,init10_85⟩
def base10_86 : Nat := baseWord 10 86
theorem init10_86 : initialOK (boxAt 10 86) (cachedGrid 10 86) base10_86 = true ∧
    basicTree 10 86 base10_86 = true := by
  have h : (initialOK (boxAt 10 86) (cachedGrid 10 86) base10_86 &&
      basicTree 10 86 base10_86) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_86 : Prepared 10 86 := Or.inr ⟨base10_86,init10_86⟩
def base10_87 : Nat := baseWord 10 87
theorem init10_87 : initialOK (boxAt 10 87) (cachedGrid 10 87) base10_87 = true ∧
    basicTree 10 87 base10_87 = true := by
  have h : (initialOK (boxAt 10 87) (cachedGrid 10 87) base10_87 &&
      basicTree 10 87 base10_87) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_87 : Prepared 10 87 := Or.inr ⟨base10_87,init10_87⟩
def base10_88 : Nat := baseWord 10 88
theorem init10_88 : initialOK (boxAt 10 88) (cachedGrid 10 88) base10_88 = true ∧
    basicTree 10 88 base10_88 = true := by
  have h : (initialOK (boxAt 10 88) (cachedGrid 10 88) base10_88 &&
      basicTree 10 88 base10_88) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_88 : Prepared 10 88 := Or.inr ⟨base10_88,init10_88⟩
def base10_89 : Nat := baseWord 10 89
theorem init10_89 : initialOK (boxAt 10 89) (cachedGrid 10 89) base10_89 = true ∧
    basicTree 10 89 base10_89 = true := by
  have h : (initialOK (boxAt 10 89) (cachedGrid 10 89) base10_89 &&
      basicTree 10 89 base10_89) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_89 : Prepared 10 89 := Or.inr ⟨base10_89,init10_89⟩
def base10_90 : Nat := baseWord 10 90
theorem init10_90 : initialOK (boxAt 10 90) (cachedGrid 10 90) base10_90 = true ∧
    basicTree 10 90 base10_90 = true := by
  have h : (initialOK (boxAt 10 90) (cachedGrid 10 90) base10_90 &&
      basicTree 10 90 base10_90) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_90 : Prepared 10 90 := Or.inr ⟨base10_90,init10_90⟩
def base10_91 : Nat := baseWord 10 91
theorem init10_91 : initialOK (boxAt 10 91) (cachedGrid 10 91) base10_91 = true ∧
    basicTree 10 91 base10_91 = true := by
  have h : (initialOK (boxAt 10 91) (cachedGrid 10 91) base10_91 &&
      basicTree 10 91 base10_91) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_91 : Prepared 10 91 := Or.inr ⟨base10_91,init10_91⟩
def base10_92 : Nat := baseWord 10 92
theorem init10_92 : initialOK (boxAt 10 92) (cachedGrid 10 92) base10_92 = true ∧
    basicTree 10 92 base10_92 = true := by
  have h : (initialOK (boxAt 10 92) (cachedGrid 10 92) base10_92 &&
      basicTree 10 92 base10_92) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_92 : Prepared 10 92 := Or.inr ⟨base10_92,init10_92⟩
def base10_93 : Nat := baseWord 10 93
theorem init10_93 : initialOK (boxAt 10 93) (cachedGrid 10 93) base10_93 = true ∧
    basicTree 10 93 base10_93 = true := by
  have h : (initialOK (boxAt 10 93) (cachedGrid 10 93) base10_93 &&
      basicTree 10 93 base10_93) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_93 : Prepared 10 93 := Or.inr ⟨base10_93,init10_93⟩
def base10_94 : Nat := baseWord 10 94
theorem init10_94 : initialOK (boxAt 10 94) (cachedGrid 10 94) base10_94 = true ∧
    basicTree 10 94 base10_94 = true := by
  have h : (initialOK (boxAt 10 94) (cachedGrid 10 94) base10_94 &&
      basicTree 10 94 base10_94) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_94 : Prepared 10 94 := Or.inr ⟨base10_94,init10_94⟩
def base10_95 : Nat := baseWord 10 95
theorem init10_95 : initialOK (boxAt 10 95) (cachedGrid 10 95) base10_95 = true ∧
    basicTree 10 95 base10_95 = true := by
  have h : (initialOK (boxAt 10 95) (cachedGrid 10 95) base10_95 &&
      basicTree 10 95 base10_95) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_95 : Prepared 10 95 := Or.inr ⟨base10_95,init10_95⟩

end Stage8Universal.D512
