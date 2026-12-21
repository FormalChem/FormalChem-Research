import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base47_80 : Nat := baseWord 47 80
theorem init47_80 : initialOK (boxAt 47 80) (cachedGrid 47 80) base47_80 = true ∧
    basicTree 47 80 base47_80 = true := by
  have h : (initialOK (boxAt 47 80) (cachedGrid 47 80) base47_80 &&
      basicTree 47 80 base47_80) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_80 : Prepared 47 80 := Or.inr ⟨base47_80,init47_80⟩
def base47_81 : Nat := baseWord 47 81
theorem init47_81 : initialOK (boxAt 47 81) (cachedGrid 47 81) base47_81 = true ∧
    basicTree 47 81 base47_81 = true := by
  have h : (initialOK (boxAt 47 81) (cachedGrid 47 81) base47_81 &&
      basicTree 47 81 base47_81) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_81 : Prepared 47 81 := Or.inr ⟨base47_81,init47_81⟩
def base47_82 : Nat := baseWord 47 82
theorem init47_82 : initialOK (boxAt 47 82) (cachedGrid 47 82) base47_82 = true ∧
    basicTree 47 82 base47_82 = true := by
  have h : (initialOK (boxAt 47 82) (cachedGrid 47 82) base47_82 &&
      basicTree 47 82 base47_82) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_82 : Prepared 47 82 := Or.inr ⟨base47_82,init47_82⟩
def base47_83 : Nat := baseWord 47 83
theorem init47_83 : initialOK (boxAt 47 83) (cachedGrid 47 83) base47_83 = true ∧
    basicTree 47 83 base47_83 = true := by
  have h : (initialOK (boxAt 47 83) (cachedGrid 47 83) base47_83 &&
      basicTree 47 83 base47_83) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_83 : Prepared 47 83 := Or.inr ⟨base47_83,init47_83⟩
def base47_84 : Nat := baseWord 47 84
theorem init47_84 : initialOK (boxAt 47 84) (cachedGrid 47 84) base47_84 = true ∧
    basicTree 47 84 base47_84 = true := by
  have h : (initialOK (boxAt 47 84) (cachedGrid 47 84) base47_84 &&
      basicTree 47 84 base47_84) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_84 : Prepared 47 84 := Or.inr ⟨base47_84,init47_84⟩
def base47_85 : Nat := baseWord 47 85
theorem init47_85 : initialOK (boxAt 47 85) (cachedGrid 47 85) base47_85 = true ∧
    basicTree 47 85 base47_85 = true := by
  have h : (initialOK (boxAt 47 85) (cachedGrid 47 85) base47_85 &&
      basicTree 47 85 base47_85) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_85 : Prepared 47 85 := Or.inr ⟨base47_85,init47_85⟩
def base47_86 : Nat := baseWord 47 86
theorem init47_86 : initialOK (boxAt 47 86) (cachedGrid 47 86) base47_86 = true ∧
    basicTree 47 86 base47_86 = true := by
  have h : (initialOK (boxAt 47 86) (cachedGrid 47 86) base47_86 &&
      basicTree 47 86 base47_86) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_86 : Prepared 47 86 := Or.inr ⟨base47_86,init47_86⟩
def base47_87 : Nat := baseWord 47 87
theorem init47_87 : initialOK (boxAt 47 87) (cachedGrid 47 87) base47_87 = true ∧
    basicTree 47 87 base47_87 = true := by
  have h : (initialOK (boxAt 47 87) (cachedGrid 47 87) base47_87 &&
      basicTree 47 87 base47_87) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_87 : Prepared 47 87 := Or.inr ⟨base47_87,init47_87⟩
def base47_88 : Nat := baseWord 47 88
theorem init47_88 : initialOK (boxAt 47 88) (cachedGrid 47 88) base47_88 = true ∧
    basicTree 47 88 base47_88 = true := by
  have h : (initialOK (boxAt 47 88) (cachedGrid 47 88) base47_88 &&
      basicTree 47 88 base47_88) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_88 : Prepared 47 88 := Or.inr ⟨base47_88,init47_88⟩
def base47_89 : Nat := baseWord 47 89
theorem init47_89 : initialOK (boxAt 47 89) (cachedGrid 47 89) base47_89 = true ∧
    basicTree 47 89 base47_89 = true := by
  have h : (initialOK (boxAt 47 89) (cachedGrid 47 89) base47_89 &&
      basicTree 47 89 base47_89) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_89 : Prepared 47 89 := Or.inr ⟨base47_89,init47_89⟩
def base47_90 : Nat := baseWord 47 90
theorem init47_90 : initialOK (boxAt 47 90) (cachedGrid 47 90) base47_90 = true ∧
    basicTree 47 90 base47_90 = true := by
  have h : (initialOK (boxAt 47 90) (cachedGrid 47 90) base47_90 &&
      basicTree 47 90 base47_90) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_90 : Prepared 47 90 := Or.inr ⟨base47_90,init47_90⟩
def base47_91 : Nat := baseWord 47 91
theorem init47_91 : initialOK (boxAt 47 91) (cachedGrid 47 91) base47_91 = true ∧
    basicTree 47 91 base47_91 = true := by
  have h : (initialOK (boxAt 47 91) (cachedGrid 47 91) base47_91 &&
      basicTree 47 91 base47_91) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_91 : Prepared 47 91 := Or.inr ⟨base47_91,init47_91⟩
def base47_92 : Nat := baseWord 47 92
theorem init47_92 : initialOK (boxAt 47 92) (cachedGrid 47 92) base47_92 = true ∧
    basicTree 47 92 base47_92 = true := by
  have h : (initialOK (boxAt 47 92) (cachedGrid 47 92) base47_92 &&
      basicTree 47 92 base47_92) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_92 : Prepared 47 92 := Or.inr ⟨base47_92,init47_92⟩
def base47_93 : Nat := baseWord 47 93
theorem init47_93 : initialOK (boxAt 47 93) (cachedGrid 47 93) base47_93 = true ∧
    basicTree 47 93 base47_93 = true := by
  have h : (initialOK (boxAt 47 93) (cachedGrid 47 93) base47_93 &&
      basicTree 47 93 base47_93) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_93 : Prepared 47 93 := Or.inr ⟨base47_93,init47_93⟩
def base47_94 : Nat := baseWord 47 94
theorem init47_94 : initialOK (boxAt 47 94) (cachedGrid 47 94) base47_94 = true ∧
    basicTree 47 94 base47_94 = true := by
  have h : (initialOK (boxAt 47 94) (cachedGrid 47 94) base47_94 &&
      basicTree 47 94 base47_94) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_94 : Prepared 47 94 := Or.inr ⟨base47_94,init47_94⟩
def base47_95 : Nat := baseWord 47 95
theorem init47_95 : initialOK (boxAt 47 95) (cachedGrid 47 95) base47_95 = true ∧
    basicTree 47 95 base47_95 = true := by
  have h : (initialOK (boxAt 47 95) (cachedGrid 47 95) base47_95 &&
      basicTree 47 95 base47_95) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_95 : Prepared 47 95 := Or.inr ⟨base47_95,init47_95⟩

end Stage8Universal.D512
