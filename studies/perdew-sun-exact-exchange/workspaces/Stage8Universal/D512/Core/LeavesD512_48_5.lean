import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base48_80 : Nat := baseWord 48 80
theorem init48_80 : initialOK (boxAt 48 80) (cachedGrid 48 80) base48_80 = true ∧
    basicTree 48 80 base48_80 = true := by
  have h : (initialOK (boxAt 48 80) (cachedGrid 48 80) base48_80 &&
      basicTree 48 80 base48_80) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_80 : Prepared 48 80 := Or.inr ⟨base48_80,init48_80⟩
def base48_81 : Nat := baseWord 48 81
theorem init48_81 : initialOK (boxAt 48 81) (cachedGrid 48 81) base48_81 = true ∧
    basicTree 48 81 base48_81 = true := by
  have h : (initialOK (boxAt 48 81) (cachedGrid 48 81) base48_81 &&
      basicTree 48 81 base48_81) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_81 : Prepared 48 81 := Or.inr ⟨base48_81,init48_81⟩
def base48_82 : Nat := baseWord 48 82
theorem init48_82 : initialOK (boxAt 48 82) (cachedGrid 48 82) base48_82 = true ∧
    basicTree 48 82 base48_82 = true := by
  have h : (initialOK (boxAt 48 82) (cachedGrid 48 82) base48_82 &&
      basicTree 48 82 base48_82) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_82 : Prepared 48 82 := Or.inr ⟨base48_82,init48_82⟩
def base48_83 : Nat := baseWord 48 83
theorem init48_83 : initialOK (boxAt 48 83) (cachedGrid 48 83) base48_83 = true ∧
    basicTree 48 83 base48_83 = true := by
  have h : (initialOK (boxAt 48 83) (cachedGrid 48 83) base48_83 &&
      basicTree 48 83 base48_83) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_83 : Prepared 48 83 := Or.inr ⟨base48_83,init48_83⟩
def base48_84 : Nat := baseWord 48 84
theorem init48_84 : initialOK (boxAt 48 84) (cachedGrid 48 84) base48_84 = true ∧
    basicTree 48 84 base48_84 = true := by
  have h : (initialOK (boxAt 48 84) (cachedGrid 48 84) base48_84 &&
      basicTree 48 84 base48_84) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_84 : Prepared 48 84 := Or.inr ⟨base48_84,init48_84⟩
def base48_85 : Nat := baseWord 48 85
theorem init48_85 : initialOK (boxAt 48 85) (cachedGrid 48 85) base48_85 = true ∧
    basicTree 48 85 base48_85 = true := by
  have h : (initialOK (boxAt 48 85) (cachedGrid 48 85) base48_85 &&
      basicTree 48 85 base48_85) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_85 : Prepared 48 85 := Or.inr ⟨base48_85,init48_85⟩
def base48_86 : Nat := baseWord 48 86
theorem init48_86 : initialOK (boxAt 48 86) (cachedGrid 48 86) base48_86 = true ∧
    basicTree 48 86 base48_86 = true := by
  have h : (initialOK (boxAt 48 86) (cachedGrid 48 86) base48_86 &&
      basicTree 48 86 base48_86) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_86 : Prepared 48 86 := Or.inr ⟨base48_86,init48_86⟩
def base48_87 : Nat := baseWord 48 87
theorem init48_87 : initialOK (boxAt 48 87) (cachedGrid 48 87) base48_87 = true ∧
    basicTree 48 87 base48_87 = true := by
  have h : (initialOK (boxAt 48 87) (cachedGrid 48 87) base48_87 &&
      basicTree 48 87 base48_87) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_87 : Prepared 48 87 := Or.inr ⟨base48_87,init48_87⟩
def base48_88 : Nat := baseWord 48 88
theorem init48_88 : initialOK (boxAt 48 88) (cachedGrid 48 88) base48_88 = true ∧
    basicTree 48 88 base48_88 = true := by
  have h : (initialOK (boxAt 48 88) (cachedGrid 48 88) base48_88 &&
      basicTree 48 88 base48_88) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_88 : Prepared 48 88 := Or.inr ⟨base48_88,init48_88⟩
def base48_89 : Nat := baseWord 48 89
theorem init48_89 : initialOK (boxAt 48 89) (cachedGrid 48 89) base48_89 = true ∧
    basicTree 48 89 base48_89 = true := by
  have h : (initialOK (boxAt 48 89) (cachedGrid 48 89) base48_89 &&
      basicTree 48 89 base48_89) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_89 : Prepared 48 89 := Or.inr ⟨base48_89,init48_89⟩
def base48_90 : Nat := baseWord 48 90
theorem init48_90 : initialOK (boxAt 48 90) (cachedGrid 48 90) base48_90 = true ∧
    basicTree 48 90 base48_90 = true := by
  have h : (initialOK (boxAt 48 90) (cachedGrid 48 90) base48_90 &&
      basicTree 48 90 base48_90) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_90 : Prepared 48 90 := Or.inr ⟨base48_90,init48_90⟩
def base48_91 : Nat := baseWord 48 91
theorem init48_91 : initialOK (boxAt 48 91) (cachedGrid 48 91) base48_91 = true ∧
    basicTree 48 91 base48_91 = true := by
  have h : (initialOK (boxAt 48 91) (cachedGrid 48 91) base48_91 &&
      basicTree 48 91 base48_91) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_91 : Prepared 48 91 := Or.inr ⟨base48_91,init48_91⟩
def base48_92 : Nat := baseWord 48 92
theorem init48_92 : initialOK (boxAt 48 92) (cachedGrid 48 92) base48_92 = true ∧
    basicTree 48 92 base48_92 = true := by
  have h : (initialOK (boxAt 48 92) (cachedGrid 48 92) base48_92 &&
      basicTree 48 92 base48_92) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_92 : Prepared 48 92 := Or.inr ⟨base48_92,init48_92⟩
def base48_93 : Nat := baseWord 48 93
theorem init48_93 : initialOK (boxAt 48 93) (cachedGrid 48 93) base48_93 = true ∧
    basicTree 48 93 base48_93 = true := by
  have h : (initialOK (boxAt 48 93) (cachedGrid 48 93) base48_93 &&
      basicTree 48 93 base48_93) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_93 : Prepared 48 93 := Or.inr ⟨base48_93,init48_93⟩
def base48_94 : Nat := baseWord 48 94
theorem init48_94 : initialOK (boxAt 48 94) (cachedGrid 48 94) base48_94 = true ∧
    basicTree 48 94 base48_94 = true := by
  have h : (initialOK (boxAt 48 94) (cachedGrid 48 94) base48_94 &&
      basicTree 48 94 base48_94) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_94 : Prepared 48 94 := Or.inr ⟨base48_94,init48_94⟩
def base48_95 : Nat := baseWord 48 95
theorem init48_95 : initialOK (boxAt 48 95) (cachedGrid 48 95) base48_95 = true ∧
    basicTree 48 95 base48_95 = true := by
  have h : (initialOK (boxAt 48 95) (cachedGrid 48 95) base48_95 &&
      basicTree 48 95 base48_95) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_95 : Prepared 48 95 := Or.inr ⟨base48_95,init48_95⟩

end Stage8Universal.D512
