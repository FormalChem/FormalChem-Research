import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base40_80 : Nat := baseWord 40 80
theorem init40_80 : initialOK (boxAt 40 80) (cachedGrid 40 80) base40_80 = true ∧
    basicTree 40 80 base40_80 = true := by
  have h : (initialOK (boxAt 40 80) (cachedGrid 40 80) base40_80 &&
      basicTree 40 80 base40_80) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_80 : Prepared 40 80 := Or.inr ⟨base40_80,init40_80⟩
def base40_81 : Nat := baseWord 40 81
theorem init40_81 : initialOK (boxAt 40 81) (cachedGrid 40 81) base40_81 = true ∧
    basicTree 40 81 base40_81 = true := by
  have h : (initialOK (boxAt 40 81) (cachedGrid 40 81) base40_81 &&
      basicTree 40 81 base40_81) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_81 : Prepared 40 81 := Or.inr ⟨base40_81,init40_81⟩
def base40_82 : Nat := baseWord 40 82
theorem init40_82 : initialOK (boxAt 40 82) (cachedGrid 40 82) base40_82 = true ∧
    basicTree 40 82 base40_82 = true := by
  have h : (initialOK (boxAt 40 82) (cachedGrid 40 82) base40_82 &&
      basicTree 40 82 base40_82) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_82 : Prepared 40 82 := Or.inr ⟨base40_82,init40_82⟩
def base40_83 : Nat := baseWord 40 83
theorem init40_83 : initialOK (boxAt 40 83) (cachedGrid 40 83) base40_83 = true ∧
    basicTree 40 83 base40_83 = true := by
  have h : (initialOK (boxAt 40 83) (cachedGrid 40 83) base40_83 &&
      basicTree 40 83 base40_83) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_83 : Prepared 40 83 := Or.inr ⟨base40_83,init40_83⟩
def base40_84 : Nat := baseWord 40 84
theorem init40_84 : initialOK (boxAt 40 84) (cachedGrid 40 84) base40_84 = true ∧
    basicTree 40 84 base40_84 = true := by
  have h : (initialOK (boxAt 40 84) (cachedGrid 40 84) base40_84 &&
      basicTree 40 84 base40_84) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_84 : Prepared 40 84 := Or.inr ⟨base40_84,init40_84⟩
def base40_85 : Nat := baseWord 40 85
theorem init40_85 : initialOK (boxAt 40 85) (cachedGrid 40 85) base40_85 = true ∧
    basicTree 40 85 base40_85 = true := by
  have h : (initialOK (boxAt 40 85) (cachedGrid 40 85) base40_85 &&
      basicTree 40 85 base40_85) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_85 : Prepared 40 85 := Or.inr ⟨base40_85,init40_85⟩
def base40_86 : Nat := baseWord 40 86
theorem init40_86 : initialOK (boxAt 40 86) (cachedGrid 40 86) base40_86 = true ∧
    basicTree 40 86 base40_86 = true := by
  have h : (initialOK (boxAt 40 86) (cachedGrid 40 86) base40_86 &&
      basicTree 40 86 base40_86) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_86 : Prepared 40 86 := Or.inr ⟨base40_86,init40_86⟩
def base40_87 : Nat := baseWord 40 87
theorem init40_87 : initialOK (boxAt 40 87) (cachedGrid 40 87) base40_87 = true ∧
    basicTree 40 87 base40_87 = true := by
  have h : (initialOK (boxAt 40 87) (cachedGrid 40 87) base40_87 &&
      basicTree 40 87 base40_87) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_87 : Prepared 40 87 := Or.inr ⟨base40_87,init40_87⟩
def base40_88 : Nat := baseWord 40 88
theorem init40_88 : initialOK (boxAt 40 88) (cachedGrid 40 88) base40_88 = true ∧
    basicTree 40 88 base40_88 = true := by
  have h : (initialOK (boxAt 40 88) (cachedGrid 40 88) base40_88 &&
      basicTree 40 88 base40_88) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_88 : Prepared 40 88 := Or.inr ⟨base40_88,init40_88⟩
def base40_89 : Nat := baseWord 40 89
theorem init40_89 : initialOK (boxAt 40 89) (cachedGrid 40 89) base40_89 = true ∧
    basicTree 40 89 base40_89 = true := by
  have h : (initialOK (boxAt 40 89) (cachedGrid 40 89) base40_89 &&
      basicTree 40 89 base40_89) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_89 : Prepared 40 89 := Or.inr ⟨base40_89,init40_89⟩
def base40_90 : Nat := baseWord 40 90
theorem init40_90 : initialOK (boxAt 40 90) (cachedGrid 40 90) base40_90 = true ∧
    basicTree 40 90 base40_90 = true := by
  have h : (initialOK (boxAt 40 90) (cachedGrid 40 90) base40_90 &&
      basicTree 40 90 base40_90) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_90 : Prepared 40 90 := Or.inr ⟨base40_90,init40_90⟩
def base40_91 : Nat := baseWord 40 91
theorem init40_91 : initialOK (boxAt 40 91) (cachedGrid 40 91) base40_91 = true ∧
    basicTree 40 91 base40_91 = true := by
  have h : (initialOK (boxAt 40 91) (cachedGrid 40 91) base40_91 &&
      basicTree 40 91 base40_91) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_91 : Prepared 40 91 := Or.inr ⟨base40_91,init40_91⟩
def base40_92 : Nat := baseWord 40 92
theorem init40_92 : initialOK (boxAt 40 92) (cachedGrid 40 92) base40_92 = true ∧
    basicTree 40 92 base40_92 = true := by
  have h : (initialOK (boxAt 40 92) (cachedGrid 40 92) base40_92 &&
      basicTree 40 92 base40_92) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_92 : Prepared 40 92 := Or.inr ⟨base40_92,init40_92⟩
def base40_93 : Nat := baseWord 40 93
theorem init40_93 : initialOK (boxAt 40 93) (cachedGrid 40 93) base40_93 = true ∧
    basicTree 40 93 base40_93 = true := by
  have h : (initialOK (boxAt 40 93) (cachedGrid 40 93) base40_93 &&
      basicTree 40 93 base40_93) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_93 : Prepared 40 93 := Or.inr ⟨base40_93,init40_93⟩
def base40_94 : Nat := baseWord 40 94
theorem init40_94 : initialOK (boxAt 40 94) (cachedGrid 40 94) base40_94 = true ∧
    basicTree 40 94 base40_94 = true := by
  have h : (initialOK (boxAt 40 94) (cachedGrid 40 94) base40_94 &&
      basicTree 40 94 base40_94) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_94 : Prepared 40 94 := Or.inr ⟨base40_94,init40_94⟩
def base40_95 : Nat := baseWord 40 95
theorem init40_95 : initialOK (boxAt 40 95) (cachedGrid 40 95) base40_95 = true ∧
    basicTree 40 95 base40_95 = true := by
  have h : (initialOK (boxAt 40 95) (cachedGrid 40 95) base40_95 &&
      basicTree 40 95 base40_95) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_95 : Prepared 40 95 := Or.inr ⟨base40_95,init40_95⟩

end Stage8Universal.D512
