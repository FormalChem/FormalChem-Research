import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base24_80 : Nat := baseWord 24 80
theorem init24_80 : initialOK (boxAt 24 80) (cachedGrid 24 80) base24_80 = true ∧
    basicTree 24 80 base24_80 = true := by
  have h : (initialOK (boxAt 24 80) (cachedGrid 24 80) base24_80 &&
      basicTree 24 80 base24_80) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_80 : Prepared 24 80 := Or.inr ⟨base24_80,init24_80⟩
def base24_81 : Nat := baseWord 24 81
theorem init24_81 : initialOK (boxAt 24 81) (cachedGrid 24 81) base24_81 = true ∧
    basicTree 24 81 base24_81 = true := by
  have h : (initialOK (boxAt 24 81) (cachedGrid 24 81) base24_81 &&
      basicTree 24 81 base24_81) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_81 : Prepared 24 81 := Or.inr ⟨base24_81,init24_81⟩
def base24_82 : Nat := baseWord 24 82
theorem init24_82 : initialOK (boxAt 24 82) (cachedGrid 24 82) base24_82 = true ∧
    basicTree 24 82 base24_82 = true := by
  have h : (initialOK (boxAt 24 82) (cachedGrid 24 82) base24_82 &&
      basicTree 24 82 base24_82) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_82 : Prepared 24 82 := Or.inr ⟨base24_82,init24_82⟩
def base24_83 : Nat := baseWord 24 83
theorem init24_83 : initialOK (boxAt 24 83) (cachedGrid 24 83) base24_83 = true ∧
    basicTree 24 83 base24_83 = true := by
  have h : (initialOK (boxAt 24 83) (cachedGrid 24 83) base24_83 &&
      basicTree 24 83 base24_83) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_83 : Prepared 24 83 := Or.inr ⟨base24_83,init24_83⟩
def base24_84 : Nat := baseWord 24 84
theorem init24_84 : initialOK (boxAt 24 84) (cachedGrid 24 84) base24_84 = true ∧
    basicTree 24 84 base24_84 = true := by
  have h : (initialOK (boxAt 24 84) (cachedGrid 24 84) base24_84 &&
      basicTree 24 84 base24_84) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_84 : Prepared 24 84 := Or.inr ⟨base24_84,init24_84⟩
def base24_85 : Nat := baseWord 24 85
theorem init24_85 : initialOK (boxAt 24 85) (cachedGrid 24 85) base24_85 = true ∧
    basicTree 24 85 base24_85 = true := by
  have h : (initialOK (boxAt 24 85) (cachedGrid 24 85) base24_85 &&
      basicTree 24 85 base24_85) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_85 : Prepared 24 85 := Or.inr ⟨base24_85,init24_85⟩
def base24_86 : Nat := baseWord 24 86
theorem init24_86 : initialOK (boxAt 24 86) (cachedGrid 24 86) base24_86 = true ∧
    basicTree 24 86 base24_86 = true := by
  have h : (initialOK (boxAt 24 86) (cachedGrid 24 86) base24_86 &&
      basicTree 24 86 base24_86) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_86 : Prepared 24 86 := Or.inr ⟨base24_86,init24_86⟩
def base24_87 : Nat := baseWord 24 87
theorem init24_87 : initialOK (boxAt 24 87) (cachedGrid 24 87) base24_87 = true ∧
    basicTree 24 87 base24_87 = true := by
  have h : (initialOK (boxAt 24 87) (cachedGrid 24 87) base24_87 &&
      basicTree 24 87 base24_87) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_87 : Prepared 24 87 := Or.inr ⟨base24_87,init24_87⟩
def base24_88 : Nat := baseWord 24 88
theorem init24_88 : initialOK (boxAt 24 88) (cachedGrid 24 88) base24_88 = true ∧
    basicTree 24 88 base24_88 = true := by
  have h : (initialOK (boxAt 24 88) (cachedGrid 24 88) base24_88 &&
      basicTree 24 88 base24_88) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_88 : Prepared 24 88 := Or.inr ⟨base24_88,init24_88⟩
def base24_89 : Nat := baseWord 24 89
theorem init24_89 : initialOK (boxAt 24 89) (cachedGrid 24 89) base24_89 = true ∧
    basicTree 24 89 base24_89 = true := by
  have h : (initialOK (boxAt 24 89) (cachedGrid 24 89) base24_89 &&
      basicTree 24 89 base24_89) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_89 : Prepared 24 89 := Or.inr ⟨base24_89,init24_89⟩
def base24_90 : Nat := baseWord 24 90
theorem init24_90 : initialOK (boxAt 24 90) (cachedGrid 24 90) base24_90 = true ∧
    basicTree 24 90 base24_90 = true := by
  have h : (initialOK (boxAt 24 90) (cachedGrid 24 90) base24_90 &&
      basicTree 24 90 base24_90) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_90 : Prepared 24 90 := Or.inr ⟨base24_90,init24_90⟩
def base24_91 : Nat := baseWord 24 91
theorem init24_91 : initialOK (boxAt 24 91) (cachedGrid 24 91) base24_91 = true ∧
    basicTree 24 91 base24_91 = true := by
  have h : (initialOK (boxAt 24 91) (cachedGrid 24 91) base24_91 &&
      basicTree 24 91 base24_91) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_91 : Prepared 24 91 := Or.inr ⟨base24_91,init24_91⟩
def base24_92 : Nat := baseWord 24 92
theorem init24_92 : initialOK (boxAt 24 92) (cachedGrid 24 92) base24_92 = true ∧
    basicTree 24 92 base24_92 = true := by
  have h : (initialOK (boxAt 24 92) (cachedGrid 24 92) base24_92 &&
      basicTree 24 92 base24_92) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_92 : Prepared 24 92 := Or.inr ⟨base24_92,init24_92⟩
def base24_93 : Nat := baseWord 24 93
theorem init24_93 : initialOK (boxAt 24 93) (cachedGrid 24 93) base24_93 = true ∧
    basicTree 24 93 base24_93 = true := by
  have h : (initialOK (boxAt 24 93) (cachedGrid 24 93) base24_93 &&
      basicTree 24 93 base24_93) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_93 : Prepared 24 93 := Or.inr ⟨base24_93,init24_93⟩
def base24_94 : Nat := baseWord 24 94
theorem init24_94 : initialOK (boxAt 24 94) (cachedGrid 24 94) base24_94 = true ∧
    basicTree 24 94 base24_94 = true := by
  have h : (initialOK (boxAt 24 94) (cachedGrid 24 94) base24_94 &&
      basicTree 24 94 base24_94) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_94 : Prepared 24 94 := Or.inr ⟨base24_94,init24_94⟩
def base24_95 : Nat := baseWord 24 95
theorem init24_95 : initialOK (boxAt 24 95) (cachedGrid 24 95) base24_95 = true ∧
    basicTree 24 95 base24_95 = true := by
  have h : (initialOK (boxAt 24 95) (cachedGrid 24 95) base24_95 &&
      basicTree 24 95 base24_95) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_95 : Prepared 24 95 := Or.inr ⟨base24_95,init24_95⟩

end Stage8Universal.D512
