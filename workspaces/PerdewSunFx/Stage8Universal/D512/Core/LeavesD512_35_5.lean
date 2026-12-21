import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base35_80 : Nat := baseWord 35 80
theorem init35_80 : initialOK (boxAt 35 80) (cachedGrid 35 80) base35_80 = true ∧
    basicTree 35 80 base35_80 = true := by
  have h : (initialOK (boxAt 35 80) (cachedGrid 35 80) base35_80 &&
      basicTree 35 80 base35_80) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_80 : Prepared 35 80 := Or.inr ⟨base35_80,init35_80⟩
def base35_81 : Nat := baseWord 35 81
theorem init35_81 : initialOK (boxAt 35 81) (cachedGrid 35 81) base35_81 = true ∧
    basicTree 35 81 base35_81 = true := by
  have h : (initialOK (boxAt 35 81) (cachedGrid 35 81) base35_81 &&
      basicTree 35 81 base35_81) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_81 : Prepared 35 81 := Or.inr ⟨base35_81,init35_81⟩
def base35_82 : Nat := baseWord 35 82
theorem init35_82 : initialOK (boxAt 35 82) (cachedGrid 35 82) base35_82 = true ∧
    basicTree 35 82 base35_82 = true := by
  have h : (initialOK (boxAt 35 82) (cachedGrid 35 82) base35_82 &&
      basicTree 35 82 base35_82) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_82 : Prepared 35 82 := Or.inr ⟨base35_82,init35_82⟩
def base35_83 : Nat := baseWord 35 83
theorem init35_83 : initialOK (boxAt 35 83) (cachedGrid 35 83) base35_83 = true ∧
    basicTree 35 83 base35_83 = true := by
  have h : (initialOK (boxAt 35 83) (cachedGrid 35 83) base35_83 &&
      basicTree 35 83 base35_83) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_83 : Prepared 35 83 := Or.inr ⟨base35_83,init35_83⟩
def base35_84 : Nat := baseWord 35 84
theorem init35_84 : initialOK (boxAt 35 84) (cachedGrid 35 84) base35_84 = true ∧
    basicTree 35 84 base35_84 = true := by
  have h : (initialOK (boxAt 35 84) (cachedGrid 35 84) base35_84 &&
      basicTree 35 84 base35_84) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_84 : Prepared 35 84 := Or.inr ⟨base35_84,init35_84⟩
def base35_85 : Nat := baseWord 35 85
theorem init35_85 : initialOK (boxAt 35 85) (cachedGrid 35 85) base35_85 = true ∧
    basicTree 35 85 base35_85 = true := by
  have h : (initialOK (boxAt 35 85) (cachedGrid 35 85) base35_85 &&
      basicTree 35 85 base35_85) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_85 : Prepared 35 85 := Or.inr ⟨base35_85,init35_85⟩
def base35_86 : Nat := baseWord 35 86
theorem init35_86 : initialOK (boxAt 35 86) (cachedGrid 35 86) base35_86 = true ∧
    basicTree 35 86 base35_86 = true := by
  have h : (initialOK (boxAt 35 86) (cachedGrid 35 86) base35_86 &&
      basicTree 35 86 base35_86) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_86 : Prepared 35 86 := Or.inr ⟨base35_86,init35_86⟩
def base35_87 : Nat := baseWord 35 87
theorem init35_87 : initialOK (boxAt 35 87) (cachedGrid 35 87) base35_87 = true ∧
    basicTree 35 87 base35_87 = true := by
  have h : (initialOK (boxAt 35 87) (cachedGrid 35 87) base35_87 &&
      basicTree 35 87 base35_87) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_87 : Prepared 35 87 := Or.inr ⟨base35_87,init35_87⟩
def base35_88 : Nat := baseWord 35 88
theorem init35_88 : initialOK (boxAt 35 88) (cachedGrid 35 88) base35_88 = true ∧
    basicTree 35 88 base35_88 = true := by
  have h : (initialOK (boxAt 35 88) (cachedGrid 35 88) base35_88 &&
      basicTree 35 88 base35_88) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_88 : Prepared 35 88 := Or.inr ⟨base35_88,init35_88⟩
def base35_89 : Nat := baseWord 35 89
theorem init35_89 : initialOK (boxAt 35 89) (cachedGrid 35 89) base35_89 = true ∧
    basicTree 35 89 base35_89 = true := by
  have h : (initialOK (boxAt 35 89) (cachedGrid 35 89) base35_89 &&
      basicTree 35 89 base35_89) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_89 : Prepared 35 89 := Or.inr ⟨base35_89,init35_89⟩
def base35_90 : Nat := baseWord 35 90
theorem init35_90 : initialOK (boxAt 35 90) (cachedGrid 35 90) base35_90 = true ∧
    basicTree 35 90 base35_90 = true := by
  have h : (initialOK (boxAt 35 90) (cachedGrid 35 90) base35_90 &&
      basicTree 35 90 base35_90) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_90 : Prepared 35 90 := Or.inr ⟨base35_90,init35_90⟩
def base35_91 : Nat := baseWord 35 91
theorem init35_91 : initialOK (boxAt 35 91) (cachedGrid 35 91) base35_91 = true ∧
    basicTree 35 91 base35_91 = true := by
  have h : (initialOK (boxAt 35 91) (cachedGrid 35 91) base35_91 &&
      basicTree 35 91 base35_91) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_91 : Prepared 35 91 := Or.inr ⟨base35_91,init35_91⟩
def base35_92 : Nat := baseWord 35 92
theorem init35_92 : initialOK (boxAt 35 92) (cachedGrid 35 92) base35_92 = true ∧
    basicTree 35 92 base35_92 = true := by
  have h : (initialOK (boxAt 35 92) (cachedGrid 35 92) base35_92 &&
      basicTree 35 92 base35_92) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_92 : Prepared 35 92 := Or.inr ⟨base35_92,init35_92⟩
def base35_93 : Nat := baseWord 35 93
theorem init35_93 : initialOK (boxAt 35 93) (cachedGrid 35 93) base35_93 = true ∧
    basicTree 35 93 base35_93 = true := by
  have h : (initialOK (boxAt 35 93) (cachedGrid 35 93) base35_93 &&
      basicTree 35 93 base35_93) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_93 : Prepared 35 93 := Or.inr ⟨base35_93,init35_93⟩
def base35_94 : Nat := baseWord 35 94
theorem init35_94 : initialOK (boxAt 35 94) (cachedGrid 35 94) base35_94 = true ∧
    basicTree 35 94 base35_94 = true := by
  have h : (initialOK (boxAt 35 94) (cachedGrid 35 94) base35_94 &&
      basicTree 35 94 base35_94) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_94 : Prepared 35 94 := Or.inr ⟨base35_94,init35_94⟩
def base35_95 : Nat := baseWord 35 95
theorem init35_95 : initialOK (boxAt 35 95) (cachedGrid 35 95) base35_95 = true ∧
    basicTree 35 95 base35_95 = true := by
  have h : (initialOK (boxAt 35 95) (cachedGrid 35 95) base35_95 &&
      basicTree 35 95 base35_95) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_95 : Prepared 35 95 := Or.inr ⟨base35_95,init35_95⟩

end Stage8Universal.D512
