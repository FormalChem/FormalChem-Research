import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base49_80 : Nat := baseWord 49 80
theorem init49_80 : initialOK (boxAt 49 80) (cachedGrid 49 80) base49_80 = true ∧
    basicTree 49 80 base49_80 = true := by
  have h : (initialOK (boxAt 49 80) (cachedGrid 49 80) base49_80 &&
      basicTree 49 80 base49_80) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_80 : Prepared 49 80 := Or.inr ⟨base49_80,init49_80⟩
def base49_81 : Nat := baseWord 49 81
theorem init49_81 : initialOK (boxAt 49 81) (cachedGrid 49 81) base49_81 = true ∧
    basicTree 49 81 base49_81 = true := by
  have h : (initialOK (boxAt 49 81) (cachedGrid 49 81) base49_81 &&
      basicTree 49 81 base49_81) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_81 : Prepared 49 81 := Or.inr ⟨base49_81,init49_81⟩
def base49_82 : Nat := baseWord 49 82
theorem init49_82 : initialOK (boxAt 49 82) (cachedGrid 49 82) base49_82 = true ∧
    basicTree 49 82 base49_82 = true := by
  have h : (initialOK (boxAt 49 82) (cachedGrid 49 82) base49_82 &&
      basicTree 49 82 base49_82) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_82 : Prepared 49 82 := Or.inr ⟨base49_82,init49_82⟩
def base49_83 : Nat := baseWord 49 83
theorem init49_83 : initialOK (boxAt 49 83) (cachedGrid 49 83) base49_83 = true ∧
    basicTree 49 83 base49_83 = true := by
  have h : (initialOK (boxAt 49 83) (cachedGrid 49 83) base49_83 &&
      basicTree 49 83 base49_83) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_83 : Prepared 49 83 := Or.inr ⟨base49_83,init49_83⟩
def base49_84 : Nat := baseWord 49 84
theorem init49_84 : initialOK (boxAt 49 84) (cachedGrid 49 84) base49_84 = true ∧
    basicTree 49 84 base49_84 = true := by
  have h : (initialOK (boxAt 49 84) (cachedGrid 49 84) base49_84 &&
      basicTree 49 84 base49_84) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_84 : Prepared 49 84 := Or.inr ⟨base49_84,init49_84⟩
def base49_85 : Nat := baseWord 49 85
theorem init49_85 : initialOK (boxAt 49 85) (cachedGrid 49 85) base49_85 = true ∧
    basicTree 49 85 base49_85 = true := by
  have h : (initialOK (boxAt 49 85) (cachedGrid 49 85) base49_85 &&
      basicTree 49 85 base49_85) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_85 : Prepared 49 85 := Or.inr ⟨base49_85,init49_85⟩
def base49_86 : Nat := baseWord 49 86
theorem init49_86 : initialOK (boxAt 49 86) (cachedGrid 49 86) base49_86 = true ∧
    basicTree 49 86 base49_86 = true := by
  have h : (initialOK (boxAt 49 86) (cachedGrid 49 86) base49_86 &&
      basicTree 49 86 base49_86) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_86 : Prepared 49 86 := Or.inr ⟨base49_86,init49_86⟩
def base49_87 : Nat := baseWord 49 87
theorem init49_87 : initialOK (boxAt 49 87) (cachedGrid 49 87) base49_87 = true ∧
    basicTree 49 87 base49_87 = true := by
  have h : (initialOK (boxAt 49 87) (cachedGrid 49 87) base49_87 &&
      basicTree 49 87 base49_87) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_87 : Prepared 49 87 := Or.inr ⟨base49_87,init49_87⟩
def base49_88 : Nat := baseWord 49 88
theorem init49_88 : initialOK (boxAt 49 88) (cachedGrid 49 88) base49_88 = true ∧
    basicTree 49 88 base49_88 = true := by
  have h : (initialOK (boxAt 49 88) (cachedGrid 49 88) base49_88 &&
      basicTree 49 88 base49_88) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_88 : Prepared 49 88 := Or.inr ⟨base49_88,init49_88⟩
def base49_89 : Nat := baseWord 49 89
theorem init49_89 : initialOK (boxAt 49 89) (cachedGrid 49 89) base49_89 = true ∧
    basicTree 49 89 base49_89 = true := by
  have h : (initialOK (boxAt 49 89) (cachedGrid 49 89) base49_89 &&
      basicTree 49 89 base49_89) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_89 : Prepared 49 89 := Or.inr ⟨base49_89,init49_89⟩
def base49_90 : Nat := baseWord 49 90
theorem init49_90 : initialOK (boxAt 49 90) (cachedGrid 49 90) base49_90 = true ∧
    basicTree 49 90 base49_90 = true := by
  have h : (initialOK (boxAt 49 90) (cachedGrid 49 90) base49_90 &&
      basicTree 49 90 base49_90) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_90 : Prepared 49 90 := Or.inr ⟨base49_90,init49_90⟩
def base49_91 : Nat := baseWord 49 91
theorem init49_91 : initialOK (boxAt 49 91) (cachedGrid 49 91) base49_91 = true ∧
    basicTree 49 91 base49_91 = true := by
  have h : (initialOK (boxAt 49 91) (cachedGrid 49 91) base49_91 &&
      basicTree 49 91 base49_91) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_91 : Prepared 49 91 := Or.inr ⟨base49_91,init49_91⟩
def base49_92 : Nat := baseWord 49 92
theorem init49_92 : initialOK (boxAt 49 92) (cachedGrid 49 92) base49_92 = true ∧
    basicTree 49 92 base49_92 = true := by
  have h : (initialOK (boxAt 49 92) (cachedGrid 49 92) base49_92 &&
      basicTree 49 92 base49_92) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_92 : Prepared 49 92 := Or.inr ⟨base49_92,init49_92⟩
def base49_93 : Nat := baseWord 49 93
theorem init49_93 : initialOK (boxAt 49 93) (cachedGrid 49 93) base49_93 = true ∧
    basicTree 49 93 base49_93 = true := by
  have h : (initialOK (boxAt 49 93) (cachedGrid 49 93) base49_93 &&
      basicTree 49 93 base49_93) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_93 : Prepared 49 93 := Or.inr ⟨base49_93,init49_93⟩
def base49_94 : Nat := baseWord 49 94
theorem init49_94 : initialOK (boxAt 49 94) (cachedGrid 49 94) base49_94 = true ∧
    basicTree 49 94 base49_94 = true := by
  have h : (initialOK (boxAt 49 94) (cachedGrid 49 94) base49_94 &&
      basicTree 49 94 base49_94) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_94 : Prepared 49 94 := Or.inr ⟨base49_94,init49_94⟩
def base49_95 : Nat := baseWord 49 95
theorem init49_95 : initialOK (boxAt 49 95) (cachedGrid 49 95) base49_95 = true ∧
    basicTree 49 95 base49_95 = true := by
  have h : (initialOK (boxAt 49 95) (cachedGrid 49 95) base49_95 &&
      basicTree 49 95 base49_95) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_95 : Prepared 49 95 := Or.inr ⟨base49_95,init49_95⟩

end Stage8Universal.D512
