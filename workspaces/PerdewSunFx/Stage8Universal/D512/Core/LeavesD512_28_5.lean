import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base28_80 : Nat := baseWord 28 80
theorem init28_80 : initialOK (boxAt 28 80) (cachedGrid 28 80) base28_80 = true ∧
    basicTree 28 80 base28_80 = true := by
  have h : (initialOK (boxAt 28 80) (cachedGrid 28 80) base28_80 &&
      basicTree 28 80 base28_80) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_80 : Prepared 28 80 := Or.inr ⟨base28_80,init28_80⟩
def base28_81 : Nat := baseWord 28 81
theorem init28_81 : initialOK (boxAt 28 81) (cachedGrid 28 81) base28_81 = true ∧
    basicTree 28 81 base28_81 = true := by
  have h : (initialOK (boxAt 28 81) (cachedGrid 28 81) base28_81 &&
      basicTree 28 81 base28_81) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_81 : Prepared 28 81 := Or.inr ⟨base28_81,init28_81⟩
def base28_82 : Nat := baseWord 28 82
theorem init28_82 : initialOK (boxAt 28 82) (cachedGrid 28 82) base28_82 = true ∧
    basicTree 28 82 base28_82 = true := by
  have h : (initialOK (boxAt 28 82) (cachedGrid 28 82) base28_82 &&
      basicTree 28 82 base28_82) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_82 : Prepared 28 82 := Or.inr ⟨base28_82,init28_82⟩
def base28_83 : Nat := baseWord 28 83
theorem init28_83 : initialOK (boxAt 28 83) (cachedGrid 28 83) base28_83 = true ∧
    basicTree 28 83 base28_83 = true := by
  have h : (initialOK (boxAt 28 83) (cachedGrid 28 83) base28_83 &&
      basicTree 28 83 base28_83) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_83 : Prepared 28 83 := Or.inr ⟨base28_83,init28_83⟩
def base28_84 : Nat := baseWord 28 84
theorem init28_84 : initialOK (boxAt 28 84) (cachedGrid 28 84) base28_84 = true ∧
    basicTree 28 84 base28_84 = true := by
  have h : (initialOK (boxAt 28 84) (cachedGrid 28 84) base28_84 &&
      basicTree 28 84 base28_84) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_84 : Prepared 28 84 := Or.inr ⟨base28_84,init28_84⟩
def base28_85 : Nat := baseWord 28 85
theorem init28_85 : initialOK (boxAt 28 85) (cachedGrid 28 85) base28_85 = true ∧
    basicTree 28 85 base28_85 = true := by
  have h : (initialOK (boxAt 28 85) (cachedGrid 28 85) base28_85 &&
      basicTree 28 85 base28_85) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_85 : Prepared 28 85 := Or.inr ⟨base28_85,init28_85⟩
def base28_86 : Nat := baseWord 28 86
theorem init28_86 : initialOK (boxAt 28 86) (cachedGrid 28 86) base28_86 = true ∧
    basicTree 28 86 base28_86 = true := by
  have h : (initialOK (boxAt 28 86) (cachedGrid 28 86) base28_86 &&
      basicTree 28 86 base28_86) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_86 : Prepared 28 86 := Or.inr ⟨base28_86,init28_86⟩
def base28_87 : Nat := baseWord 28 87
theorem init28_87 : initialOK (boxAt 28 87) (cachedGrid 28 87) base28_87 = true ∧
    basicTree 28 87 base28_87 = true := by
  have h : (initialOK (boxAt 28 87) (cachedGrid 28 87) base28_87 &&
      basicTree 28 87 base28_87) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_87 : Prepared 28 87 := Or.inr ⟨base28_87,init28_87⟩
def base28_88 : Nat := baseWord 28 88
theorem init28_88 : initialOK (boxAt 28 88) (cachedGrid 28 88) base28_88 = true ∧
    basicTree 28 88 base28_88 = true := by
  have h : (initialOK (boxAt 28 88) (cachedGrid 28 88) base28_88 &&
      basicTree 28 88 base28_88) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_88 : Prepared 28 88 := Or.inr ⟨base28_88,init28_88⟩
def base28_89 : Nat := baseWord 28 89
theorem init28_89 : initialOK (boxAt 28 89) (cachedGrid 28 89) base28_89 = true ∧
    basicTree 28 89 base28_89 = true := by
  have h : (initialOK (boxAt 28 89) (cachedGrid 28 89) base28_89 &&
      basicTree 28 89 base28_89) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_89 : Prepared 28 89 := Or.inr ⟨base28_89,init28_89⟩
def base28_90 : Nat := baseWord 28 90
theorem init28_90 : initialOK (boxAt 28 90) (cachedGrid 28 90) base28_90 = true ∧
    basicTree 28 90 base28_90 = true := by
  have h : (initialOK (boxAt 28 90) (cachedGrid 28 90) base28_90 &&
      basicTree 28 90 base28_90) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_90 : Prepared 28 90 := Or.inr ⟨base28_90,init28_90⟩
def base28_91 : Nat := baseWord 28 91
theorem init28_91 : initialOK (boxAt 28 91) (cachedGrid 28 91) base28_91 = true ∧
    basicTree 28 91 base28_91 = true := by
  have h : (initialOK (boxAt 28 91) (cachedGrid 28 91) base28_91 &&
      basicTree 28 91 base28_91) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_91 : Prepared 28 91 := Or.inr ⟨base28_91,init28_91⟩
def base28_92 : Nat := baseWord 28 92
theorem init28_92 : initialOK (boxAt 28 92) (cachedGrid 28 92) base28_92 = true ∧
    basicTree 28 92 base28_92 = true := by
  have h : (initialOK (boxAt 28 92) (cachedGrid 28 92) base28_92 &&
      basicTree 28 92 base28_92) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_92 : Prepared 28 92 := Or.inr ⟨base28_92,init28_92⟩
def base28_93 : Nat := baseWord 28 93
theorem init28_93 : initialOK (boxAt 28 93) (cachedGrid 28 93) base28_93 = true ∧
    basicTree 28 93 base28_93 = true := by
  have h : (initialOK (boxAt 28 93) (cachedGrid 28 93) base28_93 &&
      basicTree 28 93 base28_93) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_93 : Prepared 28 93 := Or.inr ⟨base28_93,init28_93⟩
def base28_94 : Nat := baseWord 28 94
theorem init28_94 : initialOK (boxAt 28 94) (cachedGrid 28 94) base28_94 = true ∧
    basicTree 28 94 base28_94 = true := by
  have h : (initialOK (boxAt 28 94) (cachedGrid 28 94) base28_94 &&
      basicTree 28 94 base28_94) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_94 : Prepared 28 94 := Or.inr ⟨base28_94,init28_94⟩
def base28_95 : Nat := baseWord 28 95
theorem init28_95 : initialOK (boxAt 28 95) (cachedGrid 28 95) base28_95 = true ∧
    basicTree 28 95 base28_95 = true := by
  have h : (initialOK (boxAt 28 95) (cachedGrid 28 95) base28_95 &&
      basicTree 28 95 base28_95) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_95 : Prepared 28 95 := Or.inr ⟨base28_95,init28_95⟩

end Stage8Universal.D512
