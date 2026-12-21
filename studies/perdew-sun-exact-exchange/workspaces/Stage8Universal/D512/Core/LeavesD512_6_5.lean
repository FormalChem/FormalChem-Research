import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_80 : Nat := baseWord 6 80
theorem init6_80 : initialOK (boxAt 6 80) (cachedGrid 6 80) base6_80 = true ∧
    basicTree 6 80 base6_80 = true := by
  have h : (initialOK (boxAt 6 80) (cachedGrid 6 80) base6_80 &&
      basicTree 6 80 base6_80) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_80 : Prepared 6 80 := Or.inr ⟨base6_80,init6_80⟩
def base6_81 : Nat := baseWord 6 81
theorem init6_81 : initialOK (boxAt 6 81) (cachedGrid 6 81) base6_81 = true ∧
    basicTree 6 81 base6_81 = true := by
  have h : (initialOK (boxAt 6 81) (cachedGrid 6 81) base6_81 &&
      basicTree 6 81 base6_81) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_81 : Prepared 6 81 := Or.inr ⟨base6_81,init6_81⟩
def base6_82 : Nat := baseWord 6 82
theorem init6_82 : initialOK (boxAt 6 82) (cachedGrid 6 82) base6_82 = true ∧
    basicTree 6 82 base6_82 = true := by
  have h : (initialOK (boxAt 6 82) (cachedGrid 6 82) base6_82 &&
      basicTree 6 82 base6_82) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_82 : Prepared 6 82 := Or.inr ⟨base6_82,init6_82⟩
def base6_83 : Nat := baseWord 6 83
theorem init6_83 : initialOK (boxAt 6 83) (cachedGrid 6 83) base6_83 = true ∧
    basicTree 6 83 base6_83 = true := by
  have h : (initialOK (boxAt 6 83) (cachedGrid 6 83) base6_83 &&
      basicTree 6 83 base6_83) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_83 : Prepared 6 83 := Or.inr ⟨base6_83,init6_83⟩
def base6_84 : Nat := baseWord 6 84
theorem init6_84 : initialOK (boxAt 6 84) (cachedGrid 6 84) base6_84 = true ∧
    basicTree 6 84 base6_84 = true := by
  have h : (initialOK (boxAt 6 84) (cachedGrid 6 84) base6_84 &&
      basicTree 6 84 base6_84) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_84 : Prepared 6 84 := Or.inr ⟨base6_84,init6_84⟩
def base6_85 : Nat := baseWord 6 85
theorem init6_85 : initialOK (boxAt 6 85) (cachedGrid 6 85) base6_85 = true ∧
    basicTree 6 85 base6_85 = true := by
  have h : (initialOK (boxAt 6 85) (cachedGrid 6 85) base6_85 &&
      basicTree 6 85 base6_85) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_85 : Prepared 6 85 := Or.inr ⟨base6_85,init6_85⟩
def base6_86 : Nat := baseWord 6 86
theorem init6_86 : initialOK (boxAt 6 86) (cachedGrid 6 86) base6_86 = true ∧
    basicTree 6 86 base6_86 = true := by
  have h : (initialOK (boxAt 6 86) (cachedGrid 6 86) base6_86 &&
      basicTree 6 86 base6_86) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_86 : Prepared 6 86 := Or.inr ⟨base6_86,init6_86⟩
def base6_87 : Nat := baseWord 6 87
theorem init6_87 : initialOK (boxAt 6 87) (cachedGrid 6 87) base6_87 = true ∧
    basicTree 6 87 base6_87 = true := by
  have h : (initialOK (boxAt 6 87) (cachedGrid 6 87) base6_87 &&
      basicTree 6 87 base6_87) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_87 : Prepared 6 87 := Or.inr ⟨base6_87,init6_87⟩
def base6_88 : Nat := baseWord 6 88
theorem init6_88 : initialOK (boxAt 6 88) (cachedGrid 6 88) base6_88 = true ∧
    basicTree 6 88 base6_88 = true := by
  have h : (initialOK (boxAt 6 88) (cachedGrid 6 88) base6_88 &&
      basicTree 6 88 base6_88) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_88 : Prepared 6 88 := Or.inr ⟨base6_88,init6_88⟩
def base6_89 : Nat := baseWord 6 89
theorem init6_89 : initialOK (boxAt 6 89) (cachedGrid 6 89) base6_89 = true ∧
    basicTree 6 89 base6_89 = true := by
  have h : (initialOK (boxAt 6 89) (cachedGrid 6 89) base6_89 &&
      basicTree 6 89 base6_89) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_89 : Prepared 6 89 := Or.inr ⟨base6_89,init6_89⟩
def base6_90 : Nat := baseWord 6 90
theorem init6_90 : initialOK (boxAt 6 90) (cachedGrid 6 90) base6_90 = true ∧
    basicTree 6 90 base6_90 = true := by
  have h : (initialOK (boxAt 6 90) (cachedGrid 6 90) base6_90 &&
      basicTree 6 90 base6_90) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_90 : Prepared 6 90 := Or.inr ⟨base6_90,init6_90⟩
def base6_91 : Nat := baseWord 6 91
theorem init6_91 : initialOK (boxAt 6 91) (cachedGrid 6 91) base6_91 = true ∧
    basicTree 6 91 base6_91 = true := by
  have h : (initialOK (boxAt 6 91) (cachedGrid 6 91) base6_91 &&
      basicTree 6 91 base6_91) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_91 : Prepared 6 91 := Or.inr ⟨base6_91,init6_91⟩
def base6_92 : Nat := baseWord 6 92
theorem init6_92 : initialOK (boxAt 6 92) (cachedGrid 6 92) base6_92 = true ∧
    basicTree 6 92 base6_92 = true := by
  have h : (initialOK (boxAt 6 92) (cachedGrid 6 92) base6_92 &&
      basicTree 6 92 base6_92) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_92 : Prepared 6 92 := Or.inr ⟨base6_92,init6_92⟩
def base6_93 : Nat := baseWord 6 93
theorem init6_93 : initialOK (boxAt 6 93) (cachedGrid 6 93) base6_93 = true ∧
    basicTree 6 93 base6_93 = true := by
  have h : (initialOK (boxAt 6 93) (cachedGrid 6 93) base6_93 &&
      basicTree 6 93 base6_93) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_93 : Prepared 6 93 := Or.inr ⟨base6_93,init6_93⟩
def base6_94 : Nat := baseWord 6 94
theorem init6_94 : initialOK (boxAt 6 94) (cachedGrid 6 94) base6_94 = true ∧
    basicTree 6 94 base6_94 = true := by
  have h : (initialOK (boxAt 6 94) (cachedGrid 6 94) base6_94 &&
      basicTree 6 94 base6_94) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_94 : Prepared 6 94 := Or.inr ⟨base6_94,init6_94⟩
def base6_95 : Nat := baseWord 6 95
theorem init6_95 : initialOK (boxAt 6 95) (cachedGrid 6 95) base6_95 = true ∧
    basicTree 6 95 base6_95 = true := by
  have h : (initialOK (boxAt 6 95) (cachedGrid 6 95) base6_95 &&
      basicTree 6 95 base6_95) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_95 : Prepared 6 95 := Or.inr ⟨base6_95,init6_95⟩

end Stage8Universal.D512
