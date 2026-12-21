import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base25_80 : Nat := baseWord 25 80
theorem init25_80 : initialOK (boxAt 25 80) (cachedGrid 25 80) base25_80 = true ∧
    basicTree 25 80 base25_80 = true := by
  have h : (initialOK (boxAt 25 80) (cachedGrid 25 80) base25_80 &&
      basicTree 25 80 base25_80) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_80 : Prepared 25 80 := Or.inr ⟨base25_80,init25_80⟩
def base25_81 : Nat := baseWord 25 81
theorem init25_81 : initialOK (boxAt 25 81) (cachedGrid 25 81) base25_81 = true ∧
    basicTree 25 81 base25_81 = true := by
  have h : (initialOK (boxAt 25 81) (cachedGrid 25 81) base25_81 &&
      basicTree 25 81 base25_81) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_81 : Prepared 25 81 := Or.inr ⟨base25_81,init25_81⟩
def base25_82 : Nat := baseWord 25 82
theorem init25_82 : initialOK (boxAt 25 82) (cachedGrid 25 82) base25_82 = true ∧
    basicTree 25 82 base25_82 = true := by
  have h : (initialOK (boxAt 25 82) (cachedGrid 25 82) base25_82 &&
      basicTree 25 82 base25_82) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_82 : Prepared 25 82 := Or.inr ⟨base25_82,init25_82⟩
def base25_83 : Nat := baseWord 25 83
theorem init25_83 : initialOK (boxAt 25 83) (cachedGrid 25 83) base25_83 = true ∧
    basicTree 25 83 base25_83 = true := by
  have h : (initialOK (boxAt 25 83) (cachedGrid 25 83) base25_83 &&
      basicTree 25 83 base25_83) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_83 : Prepared 25 83 := Or.inr ⟨base25_83,init25_83⟩
def base25_84 : Nat := baseWord 25 84
theorem init25_84 : initialOK (boxAt 25 84) (cachedGrid 25 84) base25_84 = true ∧
    basicTree 25 84 base25_84 = true := by
  have h : (initialOK (boxAt 25 84) (cachedGrid 25 84) base25_84 &&
      basicTree 25 84 base25_84) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_84 : Prepared 25 84 := Or.inr ⟨base25_84,init25_84⟩
def base25_85 : Nat := baseWord 25 85
theorem init25_85 : initialOK (boxAt 25 85) (cachedGrid 25 85) base25_85 = true ∧
    basicTree 25 85 base25_85 = true := by
  have h : (initialOK (boxAt 25 85) (cachedGrid 25 85) base25_85 &&
      basicTree 25 85 base25_85) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_85 : Prepared 25 85 := Or.inr ⟨base25_85,init25_85⟩
def base25_86 : Nat := baseWord 25 86
theorem init25_86 : initialOK (boxAt 25 86) (cachedGrid 25 86) base25_86 = true ∧
    basicTree 25 86 base25_86 = true := by
  have h : (initialOK (boxAt 25 86) (cachedGrid 25 86) base25_86 &&
      basicTree 25 86 base25_86) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_86 : Prepared 25 86 := Or.inr ⟨base25_86,init25_86⟩
def base25_87 : Nat := baseWord 25 87
theorem init25_87 : initialOK (boxAt 25 87) (cachedGrid 25 87) base25_87 = true ∧
    basicTree 25 87 base25_87 = true := by
  have h : (initialOK (boxAt 25 87) (cachedGrid 25 87) base25_87 &&
      basicTree 25 87 base25_87) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_87 : Prepared 25 87 := Or.inr ⟨base25_87,init25_87⟩
def base25_88 : Nat := baseWord 25 88
theorem init25_88 : initialOK (boxAt 25 88) (cachedGrid 25 88) base25_88 = true ∧
    basicTree 25 88 base25_88 = true := by
  have h : (initialOK (boxAt 25 88) (cachedGrid 25 88) base25_88 &&
      basicTree 25 88 base25_88) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_88 : Prepared 25 88 := Or.inr ⟨base25_88,init25_88⟩
def base25_89 : Nat := baseWord 25 89
theorem init25_89 : initialOK (boxAt 25 89) (cachedGrid 25 89) base25_89 = true ∧
    basicTree 25 89 base25_89 = true := by
  have h : (initialOK (boxAt 25 89) (cachedGrid 25 89) base25_89 &&
      basicTree 25 89 base25_89) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_89 : Prepared 25 89 := Or.inr ⟨base25_89,init25_89⟩
def base25_90 : Nat := baseWord 25 90
theorem init25_90 : initialOK (boxAt 25 90) (cachedGrid 25 90) base25_90 = true ∧
    basicTree 25 90 base25_90 = true := by
  have h : (initialOK (boxAt 25 90) (cachedGrid 25 90) base25_90 &&
      basicTree 25 90 base25_90) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_90 : Prepared 25 90 := Or.inr ⟨base25_90,init25_90⟩
def base25_91 : Nat := baseWord 25 91
theorem init25_91 : initialOK (boxAt 25 91) (cachedGrid 25 91) base25_91 = true ∧
    basicTree 25 91 base25_91 = true := by
  have h : (initialOK (boxAt 25 91) (cachedGrid 25 91) base25_91 &&
      basicTree 25 91 base25_91) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_91 : Prepared 25 91 := Or.inr ⟨base25_91,init25_91⟩
def base25_92 : Nat := baseWord 25 92
theorem init25_92 : initialOK (boxAt 25 92) (cachedGrid 25 92) base25_92 = true ∧
    basicTree 25 92 base25_92 = true := by
  have h : (initialOK (boxAt 25 92) (cachedGrid 25 92) base25_92 &&
      basicTree 25 92 base25_92) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_92 : Prepared 25 92 := Or.inr ⟨base25_92,init25_92⟩
def base25_93 : Nat := baseWord 25 93
theorem init25_93 : initialOK (boxAt 25 93) (cachedGrid 25 93) base25_93 = true ∧
    basicTree 25 93 base25_93 = true := by
  have h : (initialOK (boxAt 25 93) (cachedGrid 25 93) base25_93 &&
      basicTree 25 93 base25_93) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_93 : Prepared 25 93 := Or.inr ⟨base25_93,init25_93⟩
def base25_94 : Nat := baseWord 25 94
theorem init25_94 : initialOK (boxAt 25 94) (cachedGrid 25 94) base25_94 = true ∧
    basicTree 25 94 base25_94 = true := by
  have h : (initialOK (boxAt 25 94) (cachedGrid 25 94) base25_94 &&
      basicTree 25 94 base25_94) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_94 : Prepared 25 94 := Or.inr ⟨base25_94,init25_94⟩
def base25_95 : Nat := baseWord 25 95
theorem init25_95 : initialOK (boxAt 25 95) (cachedGrid 25 95) base25_95 = true ∧
    basicTree 25 95 base25_95 = true := by
  have h : (initialOK (boxAt 25 95) (cachedGrid 25 95) base25_95 &&
      basicTree 25 95 base25_95) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_95 : Prepared 25 95 := Or.inr ⟨base25_95,init25_95⟩

end Stage8Universal.D512
