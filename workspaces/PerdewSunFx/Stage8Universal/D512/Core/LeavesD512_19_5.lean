import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base19_80 : Nat := baseWord 19 80
theorem init19_80 : initialOK (boxAt 19 80) (cachedGrid 19 80) base19_80 = true ∧
    basicTree 19 80 base19_80 = true := by
  have h : (initialOK (boxAt 19 80) (cachedGrid 19 80) base19_80 &&
      basicTree 19 80 base19_80) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_80 : Prepared 19 80 := Or.inr ⟨base19_80,init19_80⟩
def base19_81 : Nat := baseWord 19 81
theorem init19_81 : initialOK (boxAt 19 81) (cachedGrid 19 81) base19_81 = true ∧
    basicTree 19 81 base19_81 = true := by
  have h : (initialOK (boxAt 19 81) (cachedGrid 19 81) base19_81 &&
      basicTree 19 81 base19_81) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_81 : Prepared 19 81 := Or.inr ⟨base19_81,init19_81⟩
def base19_82 : Nat := baseWord 19 82
theorem init19_82 : initialOK (boxAt 19 82) (cachedGrid 19 82) base19_82 = true ∧
    basicTree 19 82 base19_82 = true := by
  have h : (initialOK (boxAt 19 82) (cachedGrid 19 82) base19_82 &&
      basicTree 19 82 base19_82) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_82 : Prepared 19 82 := Or.inr ⟨base19_82,init19_82⟩
def base19_83 : Nat := baseWord 19 83
theorem init19_83 : initialOK (boxAt 19 83) (cachedGrid 19 83) base19_83 = true ∧
    basicTree 19 83 base19_83 = true := by
  have h : (initialOK (boxAt 19 83) (cachedGrid 19 83) base19_83 &&
      basicTree 19 83 base19_83) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_83 : Prepared 19 83 := Or.inr ⟨base19_83,init19_83⟩
def base19_84 : Nat := baseWord 19 84
theorem init19_84 : initialOK (boxAt 19 84) (cachedGrid 19 84) base19_84 = true ∧
    basicTree 19 84 base19_84 = true := by
  have h : (initialOK (boxAt 19 84) (cachedGrid 19 84) base19_84 &&
      basicTree 19 84 base19_84) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_84 : Prepared 19 84 := Or.inr ⟨base19_84,init19_84⟩
def base19_85 : Nat := baseWord 19 85
theorem init19_85 : initialOK (boxAt 19 85) (cachedGrid 19 85) base19_85 = true ∧
    basicTree 19 85 base19_85 = true := by
  have h : (initialOK (boxAt 19 85) (cachedGrid 19 85) base19_85 &&
      basicTree 19 85 base19_85) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_85 : Prepared 19 85 := Or.inr ⟨base19_85,init19_85⟩
def base19_86 : Nat := baseWord 19 86
theorem init19_86 : initialOK (boxAt 19 86) (cachedGrid 19 86) base19_86 = true ∧
    basicTree 19 86 base19_86 = true := by
  have h : (initialOK (boxAt 19 86) (cachedGrid 19 86) base19_86 &&
      basicTree 19 86 base19_86) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_86 : Prepared 19 86 := Or.inr ⟨base19_86,init19_86⟩
def base19_87 : Nat := baseWord 19 87
theorem init19_87 : initialOK (boxAt 19 87) (cachedGrid 19 87) base19_87 = true ∧
    basicTree 19 87 base19_87 = true := by
  have h : (initialOK (boxAt 19 87) (cachedGrid 19 87) base19_87 &&
      basicTree 19 87 base19_87) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_87 : Prepared 19 87 := Or.inr ⟨base19_87,init19_87⟩
def base19_88 : Nat := baseWord 19 88
theorem init19_88 : initialOK (boxAt 19 88) (cachedGrid 19 88) base19_88 = true ∧
    basicTree 19 88 base19_88 = true := by
  have h : (initialOK (boxAt 19 88) (cachedGrid 19 88) base19_88 &&
      basicTree 19 88 base19_88) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_88 : Prepared 19 88 := Or.inr ⟨base19_88,init19_88⟩
def base19_89 : Nat := baseWord 19 89
theorem init19_89 : initialOK (boxAt 19 89) (cachedGrid 19 89) base19_89 = true ∧
    basicTree 19 89 base19_89 = true := by
  have h : (initialOK (boxAt 19 89) (cachedGrid 19 89) base19_89 &&
      basicTree 19 89 base19_89) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_89 : Prepared 19 89 := Or.inr ⟨base19_89,init19_89⟩
def base19_90 : Nat := baseWord 19 90
theorem init19_90 : initialOK (boxAt 19 90) (cachedGrid 19 90) base19_90 = true ∧
    basicTree 19 90 base19_90 = true := by
  have h : (initialOK (boxAt 19 90) (cachedGrid 19 90) base19_90 &&
      basicTree 19 90 base19_90) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_90 : Prepared 19 90 := Or.inr ⟨base19_90,init19_90⟩
def base19_91 : Nat := baseWord 19 91
theorem init19_91 : initialOK (boxAt 19 91) (cachedGrid 19 91) base19_91 = true ∧
    basicTree 19 91 base19_91 = true := by
  have h : (initialOK (boxAt 19 91) (cachedGrid 19 91) base19_91 &&
      basicTree 19 91 base19_91) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_91 : Prepared 19 91 := Or.inr ⟨base19_91,init19_91⟩
def base19_92 : Nat := baseWord 19 92
theorem init19_92 : initialOK (boxAt 19 92) (cachedGrid 19 92) base19_92 = true ∧
    basicTree 19 92 base19_92 = true := by
  have h : (initialOK (boxAt 19 92) (cachedGrid 19 92) base19_92 &&
      basicTree 19 92 base19_92) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_92 : Prepared 19 92 := Or.inr ⟨base19_92,init19_92⟩
def base19_93 : Nat := baseWord 19 93
theorem init19_93 : initialOK (boxAt 19 93) (cachedGrid 19 93) base19_93 = true ∧
    basicTree 19 93 base19_93 = true := by
  have h : (initialOK (boxAt 19 93) (cachedGrid 19 93) base19_93 &&
      basicTree 19 93 base19_93) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_93 : Prepared 19 93 := Or.inr ⟨base19_93,init19_93⟩
def base19_94 : Nat := baseWord 19 94
theorem init19_94 : initialOK (boxAt 19 94) (cachedGrid 19 94) base19_94 = true ∧
    basicTree 19 94 base19_94 = true := by
  have h : (initialOK (boxAt 19 94) (cachedGrid 19 94) base19_94 &&
      basicTree 19 94 base19_94) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_94 : Prepared 19 94 := Or.inr ⟨base19_94,init19_94⟩
def base19_95 : Nat := baseWord 19 95
theorem init19_95 : initialOK (boxAt 19 95) (cachedGrid 19 95) base19_95 = true ∧
    basicTree 19 95 base19_95 = true := by
  have h : (initialOK (boxAt 19 95) (cachedGrid 19 95) base19_95 &&
      basicTree 19 95 base19_95) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_95 : Prepared 19 95 := Or.inr ⟨base19_95,init19_95⟩

end Stage8Universal.D512
