import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_80 : Nat := baseWord 0 80
theorem init0_80 : initialOK (boxAt 0 80) (cachedGrid 0 80) base0_80 = true ∧
    basicTree 0 80 base0_80 = true := by
  have h : (initialOK (boxAt 0 80) (cachedGrid 0 80) base0_80 &&
      basicTree 0 80 base0_80) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_80 : Prepared 0 80 := Or.inr ⟨base0_80,init0_80⟩
def base0_81 : Nat := baseWord 0 81
theorem init0_81 : initialOK (boxAt 0 81) (cachedGrid 0 81) base0_81 = true ∧
    basicTree 0 81 base0_81 = true := by
  have h : (initialOK (boxAt 0 81) (cachedGrid 0 81) base0_81 &&
      basicTree 0 81 base0_81) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_81 : Prepared 0 81 := Or.inr ⟨base0_81,init0_81⟩
def base0_82 : Nat := baseWord 0 82
theorem init0_82 : initialOK (boxAt 0 82) (cachedGrid 0 82) base0_82 = true ∧
    basicTree 0 82 base0_82 = true := by
  have h : (initialOK (boxAt 0 82) (cachedGrid 0 82) base0_82 &&
      basicTree 0 82 base0_82) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_82 : Prepared 0 82 := Or.inr ⟨base0_82,init0_82⟩
def base0_83 : Nat := baseWord 0 83
theorem init0_83 : initialOK (boxAt 0 83) (cachedGrid 0 83) base0_83 = true ∧
    basicTree 0 83 base0_83 = true := by
  have h : (initialOK (boxAt 0 83) (cachedGrid 0 83) base0_83 &&
      basicTree 0 83 base0_83) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_83 : Prepared 0 83 := Or.inr ⟨base0_83,init0_83⟩
def base0_84 : Nat := baseWord 0 84
theorem init0_84 : initialOK (boxAt 0 84) (cachedGrid 0 84) base0_84 = true ∧
    basicTree 0 84 base0_84 = true := by
  have h : (initialOK (boxAt 0 84) (cachedGrid 0 84) base0_84 &&
      basicTree 0 84 base0_84) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_84 : Prepared 0 84 := Or.inr ⟨base0_84,init0_84⟩
def base0_85 : Nat := baseWord 0 85
theorem init0_85 : initialOK (boxAt 0 85) (cachedGrid 0 85) base0_85 = true ∧
    basicTree 0 85 base0_85 = true := by
  have h : (initialOK (boxAt 0 85) (cachedGrid 0 85) base0_85 &&
      basicTree 0 85 base0_85) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_85 : Prepared 0 85 := Or.inr ⟨base0_85,init0_85⟩
def base0_86 : Nat := baseWord 0 86
theorem init0_86 : initialOK (boxAt 0 86) (cachedGrid 0 86) base0_86 = true ∧
    basicTree 0 86 base0_86 = true := by
  have h : (initialOK (boxAt 0 86) (cachedGrid 0 86) base0_86 &&
      basicTree 0 86 base0_86) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_86 : Prepared 0 86 := Or.inr ⟨base0_86,init0_86⟩
def base0_87 : Nat := baseWord 0 87
theorem init0_87 : initialOK (boxAt 0 87) (cachedGrid 0 87) base0_87 = true ∧
    basicTree 0 87 base0_87 = true := by
  have h : (initialOK (boxAt 0 87) (cachedGrid 0 87) base0_87 &&
      basicTree 0 87 base0_87) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_87 : Prepared 0 87 := Or.inr ⟨base0_87,init0_87⟩
def base0_88 : Nat := baseWord 0 88
theorem init0_88 : initialOK (boxAt 0 88) (cachedGrid 0 88) base0_88 = true ∧
    basicTree 0 88 base0_88 = true := by
  have h : (initialOK (boxAt 0 88) (cachedGrid 0 88) base0_88 &&
      basicTree 0 88 base0_88) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_88 : Prepared 0 88 := Or.inr ⟨base0_88,init0_88⟩
def base0_89 : Nat := baseWord 0 89
theorem init0_89 : initialOK (boxAt 0 89) (cachedGrid 0 89) base0_89 = true ∧
    basicTree 0 89 base0_89 = true := by
  have h : (initialOK (boxAt 0 89) (cachedGrid 0 89) base0_89 &&
      basicTree 0 89 base0_89) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_89 : Prepared 0 89 := Or.inr ⟨base0_89,init0_89⟩
def base0_90 : Nat := baseWord 0 90
theorem init0_90 : initialOK (boxAt 0 90) (cachedGrid 0 90) base0_90 = true ∧
    basicTree 0 90 base0_90 = true := by
  have h : (initialOK (boxAt 0 90) (cachedGrid 0 90) base0_90 &&
      basicTree 0 90 base0_90) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_90 : Prepared 0 90 := Or.inr ⟨base0_90,init0_90⟩
def base0_91 : Nat := baseWord 0 91
theorem init0_91 : initialOK (boxAt 0 91) (cachedGrid 0 91) base0_91 = true ∧
    basicTree 0 91 base0_91 = true := by
  have h : (initialOK (boxAt 0 91) (cachedGrid 0 91) base0_91 &&
      basicTree 0 91 base0_91) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_91 : Prepared 0 91 := Or.inr ⟨base0_91,init0_91⟩
def base0_92 : Nat := baseWord 0 92
theorem init0_92 : initialOK (boxAt 0 92) (cachedGrid 0 92) base0_92 = true ∧
    basicTree 0 92 base0_92 = true := by
  have h : (initialOK (boxAt 0 92) (cachedGrid 0 92) base0_92 &&
      basicTree 0 92 base0_92) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_92 : Prepared 0 92 := Or.inr ⟨base0_92,init0_92⟩
def base0_93 : Nat := baseWord 0 93
theorem init0_93 : initialOK (boxAt 0 93) (cachedGrid 0 93) base0_93 = true ∧
    basicTree 0 93 base0_93 = true := by
  have h : (initialOK (boxAt 0 93) (cachedGrid 0 93) base0_93 &&
      basicTree 0 93 base0_93) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_93 : Prepared 0 93 := Or.inr ⟨base0_93,init0_93⟩
def base0_94 : Nat := baseWord 0 94
theorem init0_94 : initialOK (boxAt 0 94) (cachedGrid 0 94) base0_94 = true ∧
    basicTree 0 94 base0_94 = true := by
  have h : (initialOK (boxAt 0 94) (cachedGrid 0 94) base0_94 &&
      basicTree 0 94 base0_94) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_94 : Prepared 0 94 := Or.inr ⟨base0_94,init0_94⟩
def base0_95 : Nat := baseWord 0 95
theorem init0_95 : initialOK (boxAt 0 95) (cachedGrid 0 95) base0_95 = true ∧
    basicTree 0 95 base0_95 = true := by
  have h : (initialOK (boxAt 0 95) (cachedGrid 0 95) base0_95 &&
      basicTree 0 95 base0_95) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_95 : Prepared 0 95 := Or.inr ⟨base0_95,init0_95⟩

end Stage8Universal.D512
