import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_80 : Nat := baseWord 7 80
theorem init7_80 : initialOK (boxAt 7 80) (cachedGrid 7 80) base7_80 = true ∧
    basicTree 7 80 base7_80 = true := by
  have h : (initialOK (boxAt 7 80) (cachedGrid 7 80) base7_80 &&
      basicTree 7 80 base7_80) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_80 : Prepared 7 80 := Or.inr ⟨base7_80,init7_80⟩
def base7_81 : Nat := baseWord 7 81
theorem init7_81 : initialOK (boxAt 7 81) (cachedGrid 7 81) base7_81 = true ∧
    basicTree 7 81 base7_81 = true := by
  have h : (initialOK (boxAt 7 81) (cachedGrid 7 81) base7_81 &&
      basicTree 7 81 base7_81) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_81 : Prepared 7 81 := Or.inr ⟨base7_81,init7_81⟩
def base7_82 : Nat := baseWord 7 82
theorem init7_82 : initialOK (boxAt 7 82) (cachedGrid 7 82) base7_82 = true ∧
    basicTree 7 82 base7_82 = true := by
  have h : (initialOK (boxAt 7 82) (cachedGrid 7 82) base7_82 &&
      basicTree 7 82 base7_82) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_82 : Prepared 7 82 := Or.inr ⟨base7_82,init7_82⟩
def base7_83 : Nat := baseWord 7 83
theorem init7_83 : initialOK (boxAt 7 83) (cachedGrid 7 83) base7_83 = true ∧
    basicTree 7 83 base7_83 = true := by
  have h : (initialOK (boxAt 7 83) (cachedGrid 7 83) base7_83 &&
      basicTree 7 83 base7_83) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_83 : Prepared 7 83 := Or.inr ⟨base7_83,init7_83⟩
def base7_84 : Nat := baseWord 7 84
theorem init7_84 : initialOK (boxAt 7 84) (cachedGrid 7 84) base7_84 = true ∧
    basicTree 7 84 base7_84 = true := by
  have h : (initialOK (boxAt 7 84) (cachedGrid 7 84) base7_84 &&
      basicTree 7 84 base7_84) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_84 : Prepared 7 84 := Or.inr ⟨base7_84,init7_84⟩
def base7_85 : Nat := baseWord 7 85
theorem init7_85 : initialOK (boxAt 7 85) (cachedGrid 7 85) base7_85 = true ∧
    basicTree 7 85 base7_85 = true := by
  have h : (initialOK (boxAt 7 85) (cachedGrid 7 85) base7_85 &&
      basicTree 7 85 base7_85) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_85 : Prepared 7 85 := Or.inr ⟨base7_85,init7_85⟩
def base7_86 : Nat := baseWord 7 86
theorem init7_86 : initialOK (boxAt 7 86) (cachedGrid 7 86) base7_86 = true ∧
    basicTree 7 86 base7_86 = true := by
  have h : (initialOK (boxAt 7 86) (cachedGrid 7 86) base7_86 &&
      basicTree 7 86 base7_86) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_86 : Prepared 7 86 := Or.inr ⟨base7_86,init7_86⟩
def base7_87 : Nat := baseWord 7 87
theorem init7_87 : initialOK (boxAt 7 87) (cachedGrid 7 87) base7_87 = true ∧
    basicTree 7 87 base7_87 = true := by
  have h : (initialOK (boxAt 7 87) (cachedGrid 7 87) base7_87 &&
      basicTree 7 87 base7_87) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_87 : Prepared 7 87 := Or.inr ⟨base7_87,init7_87⟩
def base7_88 : Nat := baseWord 7 88
theorem init7_88 : initialOK (boxAt 7 88) (cachedGrid 7 88) base7_88 = true ∧
    basicTree 7 88 base7_88 = true := by
  have h : (initialOK (boxAt 7 88) (cachedGrid 7 88) base7_88 &&
      basicTree 7 88 base7_88) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_88 : Prepared 7 88 := Or.inr ⟨base7_88,init7_88⟩
def base7_89 : Nat := baseWord 7 89
theorem init7_89 : initialOK (boxAt 7 89) (cachedGrid 7 89) base7_89 = true ∧
    basicTree 7 89 base7_89 = true := by
  have h : (initialOK (boxAt 7 89) (cachedGrid 7 89) base7_89 &&
      basicTree 7 89 base7_89) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_89 : Prepared 7 89 := Or.inr ⟨base7_89,init7_89⟩
def base7_90 : Nat := baseWord 7 90
theorem init7_90 : initialOK (boxAt 7 90) (cachedGrid 7 90) base7_90 = true ∧
    basicTree 7 90 base7_90 = true := by
  have h : (initialOK (boxAt 7 90) (cachedGrid 7 90) base7_90 &&
      basicTree 7 90 base7_90) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_90 : Prepared 7 90 := Or.inr ⟨base7_90,init7_90⟩
def base7_91 : Nat := baseWord 7 91
theorem init7_91 : initialOK (boxAt 7 91) (cachedGrid 7 91) base7_91 = true ∧
    basicTree 7 91 base7_91 = true := by
  have h : (initialOK (boxAt 7 91) (cachedGrid 7 91) base7_91 &&
      basicTree 7 91 base7_91) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_91 : Prepared 7 91 := Or.inr ⟨base7_91,init7_91⟩
def base7_92 : Nat := baseWord 7 92
theorem init7_92 : initialOK (boxAt 7 92) (cachedGrid 7 92) base7_92 = true ∧
    basicTree 7 92 base7_92 = true := by
  have h : (initialOK (boxAt 7 92) (cachedGrid 7 92) base7_92 &&
      basicTree 7 92 base7_92) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_92 : Prepared 7 92 := Or.inr ⟨base7_92,init7_92⟩
def base7_93 : Nat := baseWord 7 93
theorem init7_93 : initialOK (boxAt 7 93) (cachedGrid 7 93) base7_93 = true ∧
    basicTree 7 93 base7_93 = true := by
  have h : (initialOK (boxAt 7 93) (cachedGrid 7 93) base7_93 &&
      basicTree 7 93 base7_93) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_93 : Prepared 7 93 := Or.inr ⟨base7_93,init7_93⟩
def base7_94 : Nat := baseWord 7 94
theorem init7_94 : initialOK (boxAt 7 94) (cachedGrid 7 94) base7_94 = true ∧
    basicTree 7 94 base7_94 = true := by
  have h : (initialOK (boxAt 7 94) (cachedGrid 7 94) base7_94 &&
      basicTree 7 94 base7_94) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_94 : Prepared 7 94 := Or.inr ⟨base7_94,init7_94⟩
def base7_95 : Nat := baseWord 7 95
theorem init7_95 : initialOK (boxAt 7 95) (cachedGrid 7 95) base7_95 = true ∧
    basicTree 7 95 base7_95 = true := by
  have h : (initialOK (boxAt 7 95) (cachedGrid 7 95) base7_95 &&
      basicTree 7 95 base7_95) = true := by
    rw [basicTree, treeAt_row 7 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep7_95 : Prepared 7 95 := Or.inr ⟨base7_95,init7_95⟩

end Stage8Universal.D512
