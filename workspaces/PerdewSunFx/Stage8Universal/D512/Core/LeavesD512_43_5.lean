import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base43_80 : Nat := baseWord 43 80
theorem init43_80 : initialOK (boxAt 43 80) (cachedGrid 43 80) base43_80 = true ∧
    basicTree 43 80 base43_80 = true := by
  have h : (initialOK (boxAt 43 80) (cachedGrid 43 80) base43_80 &&
      basicTree 43 80 base43_80) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_80 : Prepared 43 80 := Or.inr ⟨base43_80,init43_80⟩
def base43_81 : Nat := baseWord 43 81
theorem init43_81 : initialOK (boxAt 43 81) (cachedGrid 43 81) base43_81 = true ∧
    basicTree 43 81 base43_81 = true := by
  have h : (initialOK (boxAt 43 81) (cachedGrid 43 81) base43_81 &&
      basicTree 43 81 base43_81) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_81 : Prepared 43 81 := Or.inr ⟨base43_81,init43_81⟩
def base43_82 : Nat := baseWord 43 82
theorem init43_82 : initialOK (boxAt 43 82) (cachedGrid 43 82) base43_82 = true ∧
    basicTree 43 82 base43_82 = true := by
  have h : (initialOK (boxAt 43 82) (cachedGrid 43 82) base43_82 &&
      basicTree 43 82 base43_82) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_82 : Prepared 43 82 := Or.inr ⟨base43_82,init43_82⟩
def base43_83 : Nat := baseWord 43 83
theorem init43_83 : initialOK (boxAt 43 83) (cachedGrid 43 83) base43_83 = true ∧
    basicTree 43 83 base43_83 = true := by
  have h : (initialOK (boxAt 43 83) (cachedGrid 43 83) base43_83 &&
      basicTree 43 83 base43_83) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_83 : Prepared 43 83 := Or.inr ⟨base43_83,init43_83⟩
def base43_84 : Nat := baseWord 43 84
theorem init43_84 : initialOK (boxAt 43 84) (cachedGrid 43 84) base43_84 = true ∧
    basicTree 43 84 base43_84 = true := by
  have h : (initialOK (boxAt 43 84) (cachedGrid 43 84) base43_84 &&
      basicTree 43 84 base43_84) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_84 : Prepared 43 84 := Or.inr ⟨base43_84,init43_84⟩
def base43_85 : Nat := baseWord 43 85
theorem init43_85 : initialOK (boxAt 43 85) (cachedGrid 43 85) base43_85 = true ∧
    basicTree 43 85 base43_85 = true := by
  have h : (initialOK (boxAt 43 85) (cachedGrid 43 85) base43_85 &&
      basicTree 43 85 base43_85) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_85 : Prepared 43 85 := Or.inr ⟨base43_85,init43_85⟩
def base43_86 : Nat := baseWord 43 86
theorem init43_86 : initialOK (boxAt 43 86) (cachedGrid 43 86) base43_86 = true ∧
    basicTree 43 86 base43_86 = true := by
  have h : (initialOK (boxAt 43 86) (cachedGrid 43 86) base43_86 &&
      basicTree 43 86 base43_86) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_86 : Prepared 43 86 := Or.inr ⟨base43_86,init43_86⟩
def base43_87 : Nat := baseWord 43 87
theorem init43_87 : initialOK (boxAt 43 87) (cachedGrid 43 87) base43_87 = true ∧
    basicTree 43 87 base43_87 = true := by
  have h : (initialOK (boxAt 43 87) (cachedGrid 43 87) base43_87 &&
      basicTree 43 87 base43_87) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_87 : Prepared 43 87 := Or.inr ⟨base43_87,init43_87⟩
def base43_88 : Nat := baseWord 43 88
theorem init43_88 : initialOK (boxAt 43 88) (cachedGrid 43 88) base43_88 = true ∧
    basicTree 43 88 base43_88 = true := by
  have h : (initialOK (boxAt 43 88) (cachedGrid 43 88) base43_88 &&
      basicTree 43 88 base43_88) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_88 : Prepared 43 88 := Or.inr ⟨base43_88,init43_88⟩
def base43_89 : Nat := baseWord 43 89
theorem init43_89 : initialOK (boxAt 43 89) (cachedGrid 43 89) base43_89 = true ∧
    basicTree 43 89 base43_89 = true := by
  have h : (initialOK (boxAt 43 89) (cachedGrid 43 89) base43_89 &&
      basicTree 43 89 base43_89) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_89 : Prepared 43 89 := Or.inr ⟨base43_89,init43_89⟩
def base43_90 : Nat := baseWord 43 90
theorem init43_90 : initialOK (boxAt 43 90) (cachedGrid 43 90) base43_90 = true ∧
    basicTree 43 90 base43_90 = true := by
  have h : (initialOK (boxAt 43 90) (cachedGrid 43 90) base43_90 &&
      basicTree 43 90 base43_90) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_90 : Prepared 43 90 := Or.inr ⟨base43_90,init43_90⟩
def base43_91 : Nat := baseWord 43 91
theorem init43_91 : initialOK (boxAt 43 91) (cachedGrid 43 91) base43_91 = true ∧
    basicTree 43 91 base43_91 = true := by
  have h : (initialOK (boxAt 43 91) (cachedGrid 43 91) base43_91 &&
      basicTree 43 91 base43_91) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_91 : Prepared 43 91 := Or.inr ⟨base43_91,init43_91⟩
def base43_92 : Nat := baseWord 43 92
theorem init43_92 : initialOK (boxAt 43 92) (cachedGrid 43 92) base43_92 = true ∧
    basicTree 43 92 base43_92 = true := by
  have h : (initialOK (boxAt 43 92) (cachedGrid 43 92) base43_92 &&
      basicTree 43 92 base43_92) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_92 : Prepared 43 92 := Or.inr ⟨base43_92,init43_92⟩
def base43_93 : Nat := baseWord 43 93
theorem init43_93 : initialOK (boxAt 43 93) (cachedGrid 43 93) base43_93 = true ∧
    basicTree 43 93 base43_93 = true := by
  have h : (initialOK (boxAt 43 93) (cachedGrid 43 93) base43_93 &&
      basicTree 43 93 base43_93) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_93 : Prepared 43 93 := Or.inr ⟨base43_93,init43_93⟩
def base43_94 : Nat := baseWord 43 94
theorem init43_94 : initialOK (boxAt 43 94) (cachedGrid 43 94) base43_94 = true ∧
    basicTree 43 94 base43_94 = true := by
  have h : (initialOK (boxAt 43 94) (cachedGrid 43 94) base43_94 &&
      basicTree 43 94 base43_94) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_94 : Prepared 43 94 := Or.inr ⟨base43_94,init43_94⟩
def base43_95 : Nat := baseWord 43 95
theorem init43_95 : initialOK (boxAt 43 95) (cachedGrid 43 95) base43_95 = true ∧
    basicTree 43 95 base43_95 = true := by
  have h : (initialOK (boxAt 43 95) (cachedGrid 43 95) base43_95 &&
      basicTree 43 95 base43_95) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_95 : Prepared 43 95 := Or.inr ⟨base43_95,init43_95⟩

end Stage8Universal.D512
