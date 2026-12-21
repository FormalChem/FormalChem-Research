import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base16_80 : Nat := baseWord 16 80
theorem init16_80 : initialOK (boxAt 16 80) (cachedGrid 16 80) base16_80 = true ∧
    basicTree 16 80 base16_80 = true := by
  have h : (initialOK (boxAt 16 80) (cachedGrid 16 80) base16_80 &&
      basicTree 16 80 base16_80) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_80 : Prepared 16 80 := Or.inr ⟨base16_80,init16_80⟩
def base16_81 : Nat := baseWord 16 81
theorem init16_81 : initialOK (boxAt 16 81) (cachedGrid 16 81) base16_81 = true ∧
    basicTree 16 81 base16_81 = true := by
  have h : (initialOK (boxAt 16 81) (cachedGrid 16 81) base16_81 &&
      basicTree 16 81 base16_81) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_81 : Prepared 16 81 := Or.inr ⟨base16_81,init16_81⟩
def base16_82 : Nat := baseWord 16 82
theorem init16_82 : initialOK (boxAt 16 82) (cachedGrid 16 82) base16_82 = true ∧
    basicTree 16 82 base16_82 = true := by
  have h : (initialOK (boxAt 16 82) (cachedGrid 16 82) base16_82 &&
      basicTree 16 82 base16_82) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_82 : Prepared 16 82 := Or.inr ⟨base16_82,init16_82⟩
def base16_83 : Nat := baseWord 16 83
theorem init16_83 : initialOK (boxAt 16 83) (cachedGrid 16 83) base16_83 = true ∧
    basicTree 16 83 base16_83 = true := by
  have h : (initialOK (boxAt 16 83) (cachedGrid 16 83) base16_83 &&
      basicTree 16 83 base16_83) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_83 : Prepared 16 83 := Or.inr ⟨base16_83,init16_83⟩
def base16_84 : Nat := baseWord 16 84
theorem init16_84 : initialOK (boxAt 16 84) (cachedGrid 16 84) base16_84 = true ∧
    basicTree 16 84 base16_84 = true := by
  have h : (initialOK (boxAt 16 84) (cachedGrid 16 84) base16_84 &&
      basicTree 16 84 base16_84) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_84 : Prepared 16 84 := Or.inr ⟨base16_84,init16_84⟩
def base16_85 : Nat := baseWord 16 85
theorem init16_85 : initialOK (boxAt 16 85) (cachedGrid 16 85) base16_85 = true ∧
    basicTree 16 85 base16_85 = true := by
  have h : (initialOK (boxAt 16 85) (cachedGrid 16 85) base16_85 &&
      basicTree 16 85 base16_85) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_85 : Prepared 16 85 := Or.inr ⟨base16_85,init16_85⟩
def base16_86 : Nat := baseWord 16 86
theorem init16_86 : initialOK (boxAt 16 86) (cachedGrid 16 86) base16_86 = true ∧
    basicTree 16 86 base16_86 = true := by
  have h : (initialOK (boxAt 16 86) (cachedGrid 16 86) base16_86 &&
      basicTree 16 86 base16_86) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_86 : Prepared 16 86 := Or.inr ⟨base16_86,init16_86⟩
def base16_87 : Nat := baseWord 16 87
theorem init16_87 : initialOK (boxAt 16 87) (cachedGrid 16 87) base16_87 = true ∧
    basicTree 16 87 base16_87 = true := by
  have h : (initialOK (boxAt 16 87) (cachedGrid 16 87) base16_87 &&
      basicTree 16 87 base16_87) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_87 : Prepared 16 87 := Or.inr ⟨base16_87,init16_87⟩
def base16_88 : Nat := baseWord 16 88
theorem init16_88 : initialOK (boxAt 16 88) (cachedGrid 16 88) base16_88 = true ∧
    basicTree 16 88 base16_88 = true := by
  have h : (initialOK (boxAt 16 88) (cachedGrid 16 88) base16_88 &&
      basicTree 16 88 base16_88) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_88 : Prepared 16 88 := Or.inr ⟨base16_88,init16_88⟩
def base16_89 : Nat := baseWord 16 89
theorem init16_89 : initialOK (boxAt 16 89) (cachedGrid 16 89) base16_89 = true ∧
    basicTree 16 89 base16_89 = true := by
  have h : (initialOK (boxAt 16 89) (cachedGrid 16 89) base16_89 &&
      basicTree 16 89 base16_89) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_89 : Prepared 16 89 := Or.inr ⟨base16_89,init16_89⟩
def base16_90 : Nat := baseWord 16 90
theorem init16_90 : initialOK (boxAt 16 90) (cachedGrid 16 90) base16_90 = true ∧
    basicTree 16 90 base16_90 = true := by
  have h : (initialOK (boxAt 16 90) (cachedGrid 16 90) base16_90 &&
      basicTree 16 90 base16_90) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_90 : Prepared 16 90 := Or.inr ⟨base16_90,init16_90⟩
def base16_91 : Nat := baseWord 16 91
theorem init16_91 : initialOK (boxAt 16 91) (cachedGrid 16 91) base16_91 = true ∧
    basicTree 16 91 base16_91 = true := by
  have h : (initialOK (boxAt 16 91) (cachedGrid 16 91) base16_91 &&
      basicTree 16 91 base16_91) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_91 : Prepared 16 91 := Or.inr ⟨base16_91,init16_91⟩
def base16_92 : Nat := baseWord 16 92
theorem init16_92 : initialOK (boxAt 16 92) (cachedGrid 16 92) base16_92 = true ∧
    basicTree 16 92 base16_92 = true := by
  have h : (initialOK (boxAt 16 92) (cachedGrid 16 92) base16_92 &&
      basicTree 16 92 base16_92) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_92 : Prepared 16 92 := Or.inr ⟨base16_92,init16_92⟩
def base16_93 : Nat := baseWord 16 93
theorem init16_93 : initialOK (boxAt 16 93) (cachedGrid 16 93) base16_93 = true ∧
    basicTree 16 93 base16_93 = true := by
  have h : (initialOK (boxAt 16 93) (cachedGrid 16 93) base16_93 &&
      basicTree 16 93 base16_93) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_93 : Prepared 16 93 := Or.inr ⟨base16_93,init16_93⟩
def base16_94 : Nat := baseWord 16 94
theorem init16_94 : initialOK (boxAt 16 94) (cachedGrid 16 94) base16_94 = true ∧
    basicTree 16 94 base16_94 = true := by
  have h : (initialOK (boxAt 16 94) (cachedGrid 16 94) base16_94 &&
      basicTree 16 94 base16_94) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_94 : Prepared 16 94 := Or.inr ⟨base16_94,init16_94⟩
def base16_95 : Nat := baseWord 16 95
theorem init16_95 : initialOK (boxAt 16 95) (cachedGrid 16 95) base16_95 = true ∧
    basicTree 16 95 base16_95 = true := by
  have h : (initialOK (boxAt 16 95) (cachedGrid 16 95) base16_95 &&
      basicTree 16 95 base16_95) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_95 : Prepared 16 95 := Or.inr ⟨base16_95,init16_95⟩

end Stage8Universal.D512
