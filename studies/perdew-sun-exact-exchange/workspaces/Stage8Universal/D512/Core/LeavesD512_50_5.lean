import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base50_80 : Nat := baseWord 50 80
theorem init50_80 : initialOK (boxAt 50 80) (cachedGrid 50 80) base50_80 = true ∧
    basicTree 50 80 base50_80 = true := by
  have h : (initialOK (boxAt 50 80) (cachedGrid 50 80) base50_80 &&
      basicTree 50 80 base50_80) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_80 : Prepared 50 80 := Or.inr ⟨base50_80,init50_80⟩
def base50_81 : Nat := baseWord 50 81
theorem init50_81 : initialOK (boxAt 50 81) (cachedGrid 50 81) base50_81 = true ∧
    basicTree 50 81 base50_81 = true := by
  have h : (initialOK (boxAt 50 81) (cachedGrid 50 81) base50_81 &&
      basicTree 50 81 base50_81) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_81 : Prepared 50 81 := Or.inr ⟨base50_81,init50_81⟩
def base50_82 : Nat := baseWord 50 82
theorem init50_82 : initialOK (boxAt 50 82) (cachedGrid 50 82) base50_82 = true ∧
    basicTree 50 82 base50_82 = true := by
  have h : (initialOK (boxAt 50 82) (cachedGrid 50 82) base50_82 &&
      basicTree 50 82 base50_82) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_82 : Prepared 50 82 := Or.inr ⟨base50_82,init50_82⟩
def base50_83 : Nat := baseWord 50 83
theorem init50_83 : initialOK (boxAt 50 83) (cachedGrid 50 83) base50_83 = true ∧
    basicTree 50 83 base50_83 = true := by
  have h : (initialOK (boxAt 50 83) (cachedGrid 50 83) base50_83 &&
      basicTree 50 83 base50_83) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_83 : Prepared 50 83 := Or.inr ⟨base50_83,init50_83⟩
def base50_84 : Nat := baseWord 50 84
theorem init50_84 : initialOK (boxAt 50 84) (cachedGrid 50 84) base50_84 = true ∧
    basicTree 50 84 base50_84 = true := by
  have h : (initialOK (boxAt 50 84) (cachedGrid 50 84) base50_84 &&
      basicTree 50 84 base50_84) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_84 : Prepared 50 84 := Or.inr ⟨base50_84,init50_84⟩
def base50_85 : Nat := baseWord 50 85
theorem init50_85 : initialOK (boxAt 50 85) (cachedGrid 50 85) base50_85 = true ∧
    basicTree 50 85 base50_85 = true := by
  have h : (initialOK (boxAt 50 85) (cachedGrid 50 85) base50_85 &&
      basicTree 50 85 base50_85) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_85 : Prepared 50 85 := Or.inr ⟨base50_85,init50_85⟩
def base50_86 : Nat := baseWord 50 86
theorem init50_86 : initialOK (boxAt 50 86) (cachedGrid 50 86) base50_86 = true ∧
    basicTree 50 86 base50_86 = true := by
  have h : (initialOK (boxAt 50 86) (cachedGrid 50 86) base50_86 &&
      basicTree 50 86 base50_86) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_86 : Prepared 50 86 := Or.inr ⟨base50_86,init50_86⟩
def base50_87 : Nat := baseWord 50 87
theorem init50_87 : initialOK (boxAt 50 87) (cachedGrid 50 87) base50_87 = true ∧
    basicTree 50 87 base50_87 = true := by
  have h : (initialOK (boxAt 50 87) (cachedGrid 50 87) base50_87 &&
      basicTree 50 87 base50_87) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_87 : Prepared 50 87 := Or.inr ⟨base50_87,init50_87⟩
def base50_88 : Nat := baseWord 50 88
theorem init50_88 : initialOK (boxAt 50 88) (cachedGrid 50 88) base50_88 = true ∧
    basicTree 50 88 base50_88 = true := by
  have h : (initialOK (boxAt 50 88) (cachedGrid 50 88) base50_88 &&
      basicTree 50 88 base50_88) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_88 : Prepared 50 88 := Or.inr ⟨base50_88,init50_88⟩
def base50_89 : Nat := baseWord 50 89
theorem init50_89 : initialOK (boxAt 50 89) (cachedGrid 50 89) base50_89 = true ∧
    basicTree 50 89 base50_89 = true := by
  have h : (initialOK (boxAt 50 89) (cachedGrid 50 89) base50_89 &&
      basicTree 50 89 base50_89) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_89 : Prepared 50 89 := Or.inr ⟨base50_89,init50_89⟩
def base50_90 : Nat := baseWord 50 90
theorem init50_90 : initialOK (boxAt 50 90) (cachedGrid 50 90) base50_90 = true ∧
    basicTree 50 90 base50_90 = true := by
  have h : (initialOK (boxAt 50 90) (cachedGrid 50 90) base50_90 &&
      basicTree 50 90 base50_90) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_90 : Prepared 50 90 := Or.inr ⟨base50_90,init50_90⟩
def base50_91 : Nat := baseWord 50 91
theorem init50_91 : initialOK (boxAt 50 91) (cachedGrid 50 91) base50_91 = true ∧
    basicTree 50 91 base50_91 = true := by
  have h : (initialOK (boxAt 50 91) (cachedGrid 50 91) base50_91 &&
      basicTree 50 91 base50_91) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_91 : Prepared 50 91 := Or.inr ⟨base50_91,init50_91⟩
def base50_92 : Nat := baseWord 50 92
theorem init50_92 : initialOK (boxAt 50 92) (cachedGrid 50 92) base50_92 = true ∧
    basicTree 50 92 base50_92 = true := by
  have h : (initialOK (boxAt 50 92) (cachedGrid 50 92) base50_92 &&
      basicTree 50 92 base50_92) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_92 : Prepared 50 92 := Or.inr ⟨base50_92,init50_92⟩
def base50_93 : Nat := baseWord 50 93
theorem init50_93 : initialOK (boxAt 50 93) (cachedGrid 50 93) base50_93 = true ∧
    basicTree 50 93 base50_93 = true := by
  have h : (initialOK (boxAt 50 93) (cachedGrid 50 93) base50_93 &&
      basicTree 50 93 base50_93) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_93 : Prepared 50 93 := Or.inr ⟨base50_93,init50_93⟩
def base50_94 : Nat := baseWord 50 94
theorem init50_94 : initialOK (boxAt 50 94) (cachedGrid 50 94) base50_94 = true ∧
    basicTree 50 94 base50_94 = true := by
  have h : (initialOK (boxAt 50 94) (cachedGrid 50 94) base50_94 &&
      basicTree 50 94 base50_94) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_94 : Prepared 50 94 := Or.inr ⟨base50_94,init50_94⟩
def base50_95 : Nat := baseWord 50 95
theorem init50_95 : initialOK (boxAt 50 95) (cachedGrid 50 95) base50_95 = true ∧
    basicTree 50 95 base50_95 = true := by
  have h : (initialOK (boxAt 50 95) (cachedGrid 50 95) base50_95 &&
      basicTree 50 95 base50_95) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_95 : Prepared 50 95 := Or.inr ⟨base50_95,init50_95⟩

end Stage8Universal.D512
