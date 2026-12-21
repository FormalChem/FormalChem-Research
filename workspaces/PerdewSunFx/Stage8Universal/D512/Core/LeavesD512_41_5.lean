import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base41_80 : Nat := baseWord 41 80
theorem init41_80 : initialOK (boxAt 41 80) (cachedGrid 41 80) base41_80 = true ∧
    basicTree 41 80 base41_80 = true := by
  have h : (initialOK (boxAt 41 80) (cachedGrid 41 80) base41_80 &&
      basicTree 41 80 base41_80) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_80 : Prepared 41 80 := Or.inr ⟨base41_80,init41_80⟩
def base41_81 : Nat := baseWord 41 81
theorem init41_81 : initialOK (boxAt 41 81) (cachedGrid 41 81) base41_81 = true ∧
    basicTree 41 81 base41_81 = true := by
  have h : (initialOK (boxAt 41 81) (cachedGrid 41 81) base41_81 &&
      basicTree 41 81 base41_81) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_81 : Prepared 41 81 := Or.inr ⟨base41_81,init41_81⟩
def base41_82 : Nat := baseWord 41 82
theorem init41_82 : initialOK (boxAt 41 82) (cachedGrid 41 82) base41_82 = true ∧
    basicTree 41 82 base41_82 = true := by
  have h : (initialOK (boxAt 41 82) (cachedGrid 41 82) base41_82 &&
      basicTree 41 82 base41_82) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_82 : Prepared 41 82 := Or.inr ⟨base41_82,init41_82⟩
def base41_83 : Nat := baseWord 41 83
theorem init41_83 : initialOK (boxAt 41 83) (cachedGrid 41 83) base41_83 = true ∧
    basicTree 41 83 base41_83 = true := by
  have h : (initialOK (boxAt 41 83) (cachedGrid 41 83) base41_83 &&
      basicTree 41 83 base41_83) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_83 : Prepared 41 83 := Or.inr ⟨base41_83,init41_83⟩
def base41_84 : Nat := baseWord 41 84
theorem init41_84 : initialOK (boxAt 41 84) (cachedGrid 41 84) base41_84 = true ∧
    basicTree 41 84 base41_84 = true := by
  have h : (initialOK (boxAt 41 84) (cachedGrid 41 84) base41_84 &&
      basicTree 41 84 base41_84) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_84 : Prepared 41 84 := Or.inr ⟨base41_84,init41_84⟩
def base41_85 : Nat := baseWord 41 85
theorem init41_85 : initialOK (boxAt 41 85) (cachedGrid 41 85) base41_85 = true ∧
    basicTree 41 85 base41_85 = true := by
  have h : (initialOK (boxAt 41 85) (cachedGrid 41 85) base41_85 &&
      basicTree 41 85 base41_85) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_85 : Prepared 41 85 := Or.inr ⟨base41_85,init41_85⟩
def base41_86 : Nat := baseWord 41 86
theorem init41_86 : initialOK (boxAt 41 86) (cachedGrid 41 86) base41_86 = true ∧
    basicTree 41 86 base41_86 = true := by
  have h : (initialOK (boxAt 41 86) (cachedGrid 41 86) base41_86 &&
      basicTree 41 86 base41_86) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_86 : Prepared 41 86 := Or.inr ⟨base41_86,init41_86⟩
def base41_87 : Nat := baseWord 41 87
theorem init41_87 : initialOK (boxAt 41 87) (cachedGrid 41 87) base41_87 = true ∧
    basicTree 41 87 base41_87 = true := by
  have h : (initialOK (boxAt 41 87) (cachedGrid 41 87) base41_87 &&
      basicTree 41 87 base41_87) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_87 : Prepared 41 87 := Or.inr ⟨base41_87,init41_87⟩
def base41_88 : Nat := baseWord 41 88
theorem init41_88 : initialOK (boxAt 41 88) (cachedGrid 41 88) base41_88 = true ∧
    basicTree 41 88 base41_88 = true := by
  have h : (initialOK (boxAt 41 88) (cachedGrid 41 88) base41_88 &&
      basicTree 41 88 base41_88) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_88 : Prepared 41 88 := Or.inr ⟨base41_88,init41_88⟩
def base41_89 : Nat := baseWord 41 89
theorem init41_89 : initialOK (boxAt 41 89) (cachedGrid 41 89) base41_89 = true ∧
    basicTree 41 89 base41_89 = true := by
  have h : (initialOK (boxAt 41 89) (cachedGrid 41 89) base41_89 &&
      basicTree 41 89 base41_89) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_89 : Prepared 41 89 := Or.inr ⟨base41_89,init41_89⟩
def base41_90 : Nat := baseWord 41 90
theorem init41_90 : initialOK (boxAt 41 90) (cachedGrid 41 90) base41_90 = true ∧
    basicTree 41 90 base41_90 = true := by
  have h : (initialOK (boxAt 41 90) (cachedGrid 41 90) base41_90 &&
      basicTree 41 90 base41_90) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_90 : Prepared 41 90 := Or.inr ⟨base41_90,init41_90⟩
def base41_91 : Nat := baseWord 41 91
theorem init41_91 : initialOK (boxAt 41 91) (cachedGrid 41 91) base41_91 = true ∧
    basicTree 41 91 base41_91 = true := by
  have h : (initialOK (boxAt 41 91) (cachedGrid 41 91) base41_91 &&
      basicTree 41 91 base41_91) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_91 : Prepared 41 91 := Or.inr ⟨base41_91,init41_91⟩
def base41_92 : Nat := baseWord 41 92
theorem init41_92 : initialOK (boxAt 41 92) (cachedGrid 41 92) base41_92 = true ∧
    basicTree 41 92 base41_92 = true := by
  have h : (initialOK (boxAt 41 92) (cachedGrid 41 92) base41_92 &&
      basicTree 41 92 base41_92) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_92 : Prepared 41 92 := Or.inr ⟨base41_92,init41_92⟩
def base41_93 : Nat := baseWord 41 93
theorem init41_93 : initialOK (boxAt 41 93) (cachedGrid 41 93) base41_93 = true ∧
    basicTree 41 93 base41_93 = true := by
  have h : (initialOK (boxAt 41 93) (cachedGrid 41 93) base41_93 &&
      basicTree 41 93 base41_93) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_93 : Prepared 41 93 := Or.inr ⟨base41_93,init41_93⟩
def base41_94 : Nat := baseWord 41 94
theorem init41_94 : initialOK (boxAt 41 94) (cachedGrid 41 94) base41_94 = true ∧
    basicTree 41 94 base41_94 = true := by
  have h : (initialOK (boxAt 41 94) (cachedGrid 41 94) base41_94 &&
      basicTree 41 94 base41_94) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_94 : Prepared 41 94 := Or.inr ⟨base41_94,init41_94⟩
def base41_95 : Nat := baseWord 41 95
theorem init41_95 : initialOK (boxAt 41 95) (cachedGrid 41 95) base41_95 = true ∧
    basicTree 41 95 base41_95 = true := by
  have h : (initialOK (boxAt 41 95) (cachedGrid 41 95) base41_95 &&
      basicTree 41 95 base41_95) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_95 : Prepared 41 95 := Or.inr ⟨base41_95,init41_95⟩

end Stage8Universal.D512
