import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base46_80 : Nat := baseWord 46 80
theorem init46_80 : initialOK (boxAt 46 80) (cachedGrid 46 80) base46_80 = true ∧
    basicTree 46 80 base46_80 = true := by
  have h : (initialOK (boxAt 46 80) (cachedGrid 46 80) base46_80 &&
      basicTree 46 80 base46_80) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_80 : Prepared 46 80 := Or.inr ⟨base46_80,init46_80⟩
def base46_81 : Nat := baseWord 46 81
theorem init46_81 : initialOK (boxAt 46 81) (cachedGrid 46 81) base46_81 = true ∧
    basicTree 46 81 base46_81 = true := by
  have h : (initialOK (boxAt 46 81) (cachedGrid 46 81) base46_81 &&
      basicTree 46 81 base46_81) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_81 : Prepared 46 81 := Or.inr ⟨base46_81,init46_81⟩
def base46_82 : Nat := baseWord 46 82
theorem init46_82 : initialOK (boxAt 46 82) (cachedGrid 46 82) base46_82 = true ∧
    basicTree 46 82 base46_82 = true := by
  have h : (initialOK (boxAt 46 82) (cachedGrid 46 82) base46_82 &&
      basicTree 46 82 base46_82) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_82 : Prepared 46 82 := Or.inr ⟨base46_82,init46_82⟩
def base46_83 : Nat := baseWord 46 83
theorem init46_83 : initialOK (boxAt 46 83) (cachedGrid 46 83) base46_83 = true ∧
    basicTree 46 83 base46_83 = true := by
  have h : (initialOK (boxAt 46 83) (cachedGrid 46 83) base46_83 &&
      basicTree 46 83 base46_83) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_83 : Prepared 46 83 := Or.inr ⟨base46_83,init46_83⟩
def base46_84 : Nat := baseWord 46 84
theorem init46_84 : initialOK (boxAt 46 84) (cachedGrid 46 84) base46_84 = true ∧
    basicTree 46 84 base46_84 = true := by
  have h : (initialOK (boxAt 46 84) (cachedGrid 46 84) base46_84 &&
      basicTree 46 84 base46_84) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_84 : Prepared 46 84 := Or.inr ⟨base46_84,init46_84⟩
def base46_85 : Nat := baseWord 46 85
theorem init46_85 : initialOK (boxAt 46 85) (cachedGrid 46 85) base46_85 = true ∧
    basicTree 46 85 base46_85 = true := by
  have h : (initialOK (boxAt 46 85) (cachedGrid 46 85) base46_85 &&
      basicTree 46 85 base46_85) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_85 : Prepared 46 85 := Or.inr ⟨base46_85,init46_85⟩
def base46_86 : Nat := baseWord 46 86
theorem init46_86 : initialOK (boxAt 46 86) (cachedGrid 46 86) base46_86 = true ∧
    basicTree 46 86 base46_86 = true := by
  have h : (initialOK (boxAt 46 86) (cachedGrid 46 86) base46_86 &&
      basicTree 46 86 base46_86) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_86 : Prepared 46 86 := Or.inr ⟨base46_86,init46_86⟩
def base46_87 : Nat := baseWord 46 87
theorem init46_87 : initialOK (boxAt 46 87) (cachedGrid 46 87) base46_87 = true ∧
    basicTree 46 87 base46_87 = true := by
  have h : (initialOK (boxAt 46 87) (cachedGrid 46 87) base46_87 &&
      basicTree 46 87 base46_87) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_87 : Prepared 46 87 := Or.inr ⟨base46_87,init46_87⟩
def base46_88 : Nat := baseWord 46 88
theorem init46_88 : initialOK (boxAt 46 88) (cachedGrid 46 88) base46_88 = true ∧
    basicTree 46 88 base46_88 = true := by
  have h : (initialOK (boxAt 46 88) (cachedGrid 46 88) base46_88 &&
      basicTree 46 88 base46_88) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_88 : Prepared 46 88 := Or.inr ⟨base46_88,init46_88⟩
def base46_89 : Nat := baseWord 46 89
theorem init46_89 : initialOK (boxAt 46 89) (cachedGrid 46 89) base46_89 = true ∧
    basicTree 46 89 base46_89 = true := by
  have h : (initialOK (boxAt 46 89) (cachedGrid 46 89) base46_89 &&
      basicTree 46 89 base46_89) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_89 : Prepared 46 89 := Or.inr ⟨base46_89,init46_89⟩
def base46_90 : Nat := baseWord 46 90
theorem init46_90 : initialOK (boxAt 46 90) (cachedGrid 46 90) base46_90 = true ∧
    basicTree 46 90 base46_90 = true := by
  have h : (initialOK (boxAt 46 90) (cachedGrid 46 90) base46_90 &&
      basicTree 46 90 base46_90) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_90 : Prepared 46 90 := Or.inr ⟨base46_90,init46_90⟩
def base46_91 : Nat := baseWord 46 91
theorem init46_91 : initialOK (boxAt 46 91) (cachedGrid 46 91) base46_91 = true ∧
    basicTree 46 91 base46_91 = true := by
  have h : (initialOK (boxAt 46 91) (cachedGrid 46 91) base46_91 &&
      basicTree 46 91 base46_91) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_91 : Prepared 46 91 := Or.inr ⟨base46_91,init46_91⟩
def base46_92 : Nat := baseWord 46 92
theorem init46_92 : initialOK (boxAt 46 92) (cachedGrid 46 92) base46_92 = true ∧
    basicTree 46 92 base46_92 = true := by
  have h : (initialOK (boxAt 46 92) (cachedGrid 46 92) base46_92 &&
      basicTree 46 92 base46_92) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_92 : Prepared 46 92 := Or.inr ⟨base46_92,init46_92⟩
def base46_93 : Nat := baseWord 46 93
theorem init46_93 : initialOK (boxAt 46 93) (cachedGrid 46 93) base46_93 = true ∧
    basicTree 46 93 base46_93 = true := by
  have h : (initialOK (boxAt 46 93) (cachedGrid 46 93) base46_93 &&
      basicTree 46 93 base46_93) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_93 : Prepared 46 93 := Or.inr ⟨base46_93,init46_93⟩
def base46_94 : Nat := baseWord 46 94
theorem init46_94 : initialOK (boxAt 46 94) (cachedGrid 46 94) base46_94 = true ∧
    basicTree 46 94 base46_94 = true := by
  have h : (initialOK (boxAt 46 94) (cachedGrid 46 94) base46_94 &&
      basicTree 46 94 base46_94) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_94 : Prepared 46 94 := Or.inr ⟨base46_94,init46_94⟩
def base46_95 : Nat := baseWord 46 95
theorem init46_95 : initialOK (boxAt 46 95) (cachedGrid 46 95) base46_95 = true ∧
    basicTree 46 95 base46_95 = true := by
  have h : (initialOK (boxAt 46 95) (cachedGrid 46 95) base46_95 &&
      basicTree 46 95 base46_95) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_95 : Prepared 46 95 := Or.inr ⟨base46_95,init46_95⟩

end Stage8Universal.D512
