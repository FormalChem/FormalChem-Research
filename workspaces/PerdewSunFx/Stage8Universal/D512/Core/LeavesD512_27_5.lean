import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base27_80 : Nat := baseWord 27 80
theorem init27_80 : initialOK (boxAt 27 80) (cachedGrid 27 80) base27_80 = true ∧
    basicTree 27 80 base27_80 = true := by
  have h : (initialOK (boxAt 27 80) (cachedGrid 27 80) base27_80 &&
      basicTree 27 80 base27_80) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_80 : Prepared 27 80 := Or.inr ⟨base27_80,init27_80⟩
def base27_81 : Nat := baseWord 27 81
theorem init27_81 : initialOK (boxAt 27 81) (cachedGrid 27 81) base27_81 = true ∧
    basicTree 27 81 base27_81 = true := by
  have h : (initialOK (boxAt 27 81) (cachedGrid 27 81) base27_81 &&
      basicTree 27 81 base27_81) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_81 : Prepared 27 81 := Or.inr ⟨base27_81,init27_81⟩
def base27_82 : Nat := baseWord 27 82
theorem init27_82 : initialOK (boxAt 27 82) (cachedGrid 27 82) base27_82 = true ∧
    basicTree 27 82 base27_82 = true := by
  have h : (initialOK (boxAt 27 82) (cachedGrid 27 82) base27_82 &&
      basicTree 27 82 base27_82) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_82 : Prepared 27 82 := Or.inr ⟨base27_82,init27_82⟩
def base27_83 : Nat := baseWord 27 83
theorem init27_83 : initialOK (boxAt 27 83) (cachedGrid 27 83) base27_83 = true ∧
    basicTree 27 83 base27_83 = true := by
  have h : (initialOK (boxAt 27 83) (cachedGrid 27 83) base27_83 &&
      basicTree 27 83 base27_83) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_83 : Prepared 27 83 := Or.inr ⟨base27_83,init27_83⟩
def base27_84 : Nat := baseWord 27 84
theorem init27_84 : initialOK (boxAt 27 84) (cachedGrid 27 84) base27_84 = true ∧
    basicTree 27 84 base27_84 = true := by
  have h : (initialOK (boxAt 27 84) (cachedGrid 27 84) base27_84 &&
      basicTree 27 84 base27_84) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_84 : Prepared 27 84 := Or.inr ⟨base27_84,init27_84⟩
def base27_85 : Nat := baseWord 27 85
theorem init27_85 : initialOK (boxAt 27 85) (cachedGrid 27 85) base27_85 = true ∧
    basicTree 27 85 base27_85 = true := by
  have h : (initialOK (boxAt 27 85) (cachedGrid 27 85) base27_85 &&
      basicTree 27 85 base27_85) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_85 : Prepared 27 85 := Or.inr ⟨base27_85,init27_85⟩
def base27_86 : Nat := baseWord 27 86
theorem init27_86 : initialOK (boxAt 27 86) (cachedGrid 27 86) base27_86 = true ∧
    basicTree 27 86 base27_86 = true := by
  have h : (initialOK (boxAt 27 86) (cachedGrid 27 86) base27_86 &&
      basicTree 27 86 base27_86) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_86 : Prepared 27 86 := Or.inr ⟨base27_86,init27_86⟩
def base27_87 : Nat := baseWord 27 87
theorem init27_87 : initialOK (boxAt 27 87) (cachedGrid 27 87) base27_87 = true ∧
    basicTree 27 87 base27_87 = true := by
  have h : (initialOK (boxAt 27 87) (cachedGrid 27 87) base27_87 &&
      basicTree 27 87 base27_87) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_87 : Prepared 27 87 := Or.inr ⟨base27_87,init27_87⟩
def base27_88 : Nat := baseWord 27 88
theorem init27_88 : initialOK (boxAt 27 88) (cachedGrid 27 88) base27_88 = true ∧
    basicTree 27 88 base27_88 = true := by
  have h : (initialOK (boxAt 27 88) (cachedGrid 27 88) base27_88 &&
      basicTree 27 88 base27_88) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_88 : Prepared 27 88 := Or.inr ⟨base27_88,init27_88⟩
def base27_89 : Nat := baseWord 27 89
theorem init27_89 : initialOK (boxAt 27 89) (cachedGrid 27 89) base27_89 = true ∧
    basicTree 27 89 base27_89 = true := by
  have h : (initialOK (boxAt 27 89) (cachedGrid 27 89) base27_89 &&
      basicTree 27 89 base27_89) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_89 : Prepared 27 89 := Or.inr ⟨base27_89,init27_89⟩
def base27_90 : Nat := baseWord 27 90
theorem init27_90 : initialOK (boxAt 27 90) (cachedGrid 27 90) base27_90 = true ∧
    basicTree 27 90 base27_90 = true := by
  have h : (initialOK (boxAt 27 90) (cachedGrid 27 90) base27_90 &&
      basicTree 27 90 base27_90) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_90 : Prepared 27 90 := Or.inr ⟨base27_90,init27_90⟩
def base27_91 : Nat := baseWord 27 91
theorem init27_91 : initialOK (boxAt 27 91) (cachedGrid 27 91) base27_91 = true ∧
    basicTree 27 91 base27_91 = true := by
  have h : (initialOK (boxAt 27 91) (cachedGrid 27 91) base27_91 &&
      basicTree 27 91 base27_91) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_91 : Prepared 27 91 := Or.inr ⟨base27_91,init27_91⟩
def base27_92 : Nat := baseWord 27 92
theorem init27_92 : initialOK (boxAt 27 92) (cachedGrid 27 92) base27_92 = true ∧
    basicTree 27 92 base27_92 = true := by
  have h : (initialOK (boxAt 27 92) (cachedGrid 27 92) base27_92 &&
      basicTree 27 92 base27_92) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_92 : Prepared 27 92 := Or.inr ⟨base27_92,init27_92⟩
def base27_93 : Nat := baseWord 27 93
theorem init27_93 : initialOK (boxAt 27 93) (cachedGrid 27 93) base27_93 = true ∧
    basicTree 27 93 base27_93 = true := by
  have h : (initialOK (boxAt 27 93) (cachedGrid 27 93) base27_93 &&
      basicTree 27 93 base27_93) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_93 : Prepared 27 93 := Or.inr ⟨base27_93,init27_93⟩
def base27_94 : Nat := baseWord 27 94
theorem init27_94 : initialOK (boxAt 27 94) (cachedGrid 27 94) base27_94 = true ∧
    basicTree 27 94 base27_94 = true := by
  have h : (initialOK (boxAt 27 94) (cachedGrid 27 94) base27_94 &&
      basicTree 27 94 base27_94) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_94 : Prepared 27 94 := Or.inr ⟨base27_94,init27_94⟩
def base27_95 : Nat := baseWord 27 95
theorem init27_95 : initialOK (boxAt 27 95) (cachedGrid 27 95) base27_95 = true ∧
    basicTree 27 95 base27_95 = true := by
  have h : (initialOK (boxAt 27 95) (cachedGrid 27 95) base27_95 &&
      basicTree 27 95 base27_95) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_95 : Prepared 27 95 := Or.inr ⟨base27_95,init27_95⟩

end Stage8Universal.D512
