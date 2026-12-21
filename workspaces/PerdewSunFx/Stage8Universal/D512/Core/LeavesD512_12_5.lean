import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base12_80 : Nat := baseWord 12 80
theorem init12_80 : initialOK (boxAt 12 80) (cachedGrid 12 80) base12_80 = true ∧
    basicTree 12 80 base12_80 = true := by
  have h : (initialOK (boxAt 12 80) (cachedGrid 12 80) base12_80 &&
      basicTree 12 80 base12_80) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_80 : Prepared 12 80 := Or.inr ⟨base12_80,init12_80⟩
def base12_81 : Nat := baseWord 12 81
theorem init12_81 : initialOK (boxAt 12 81) (cachedGrid 12 81) base12_81 = true ∧
    basicTree 12 81 base12_81 = true := by
  have h : (initialOK (boxAt 12 81) (cachedGrid 12 81) base12_81 &&
      basicTree 12 81 base12_81) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_81 : Prepared 12 81 := Or.inr ⟨base12_81,init12_81⟩
def base12_82 : Nat := baseWord 12 82
theorem init12_82 : initialOK (boxAt 12 82) (cachedGrid 12 82) base12_82 = true ∧
    basicTree 12 82 base12_82 = true := by
  have h : (initialOK (boxAt 12 82) (cachedGrid 12 82) base12_82 &&
      basicTree 12 82 base12_82) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_82 : Prepared 12 82 := Or.inr ⟨base12_82,init12_82⟩
def base12_83 : Nat := baseWord 12 83
theorem init12_83 : initialOK (boxAt 12 83) (cachedGrid 12 83) base12_83 = true ∧
    basicTree 12 83 base12_83 = true := by
  have h : (initialOK (boxAt 12 83) (cachedGrid 12 83) base12_83 &&
      basicTree 12 83 base12_83) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_83 : Prepared 12 83 := Or.inr ⟨base12_83,init12_83⟩
def base12_84 : Nat := baseWord 12 84
theorem init12_84 : initialOK (boxAt 12 84) (cachedGrid 12 84) base12_84 = true ∧
    basicTree 12 84 base12_84 = true := by
  have h : (initialOK (boxAt 12 84) (cachedGrid 12 84) base12_84 &&
      basicTree 12 84 base12_84) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_84 : Prepared 12 84 := Or.inr ⟨base12_84,init12_84⟩
def base12_85 : Nat := baseWord 12 85
theorem init12_85 : initialOK (boxAt 12 85) (cachedGrid 12 85) base12_85 = true ∧
    basicTree 12 85 base12_85 = true := by
  have h : (initialOK (boxAt 12 85) (cachedGrid 12 85) base12_85 &&
      basicTree 12 85 base12_85) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_85 : Prepared 12 85 := Or.inr ⟨base12_85,init12_85⟩
def base12_86 : Nat := baseWord 12 86
theorem init12_86 : initialOK (boxAt 12 86) (cachedGrid 12 86) base12_86 = true ∧
    basicTree 12 86 base12_86 = true := by
  have h : (initialOK (boxAt 12 86) (cachedGrid 12 86) base12_86 &&
      basicTree 12 86 base12_86) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_86 : Prepared 12 86 := Or.inr ⟨base12_86,init12_86⟩
def base12_87 : Nat := baseWord 12 87
theorem init12_87 : initialOK (boxAt 12 87) (cachedGrid 12 87) base12_87 = true ∧
    basicTree 12 87 base12_87 = true := by
  have h : (initialOK (boxAt 12 87) (cachedGrid 12 87) base12_87 &&
      basicTree 12 87 base12_87) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_87 : Prepared 12 87 := Or.inr ⟨base12_87,init12_87⟩
def base12_88 : Nat := baseWord 12 88
theorem init12_88 : initialOK (boxAt 12 88) (cachedGrid 12 88) base12_88 = true ∧
    basicTree 12 88 base12_88 = true := by
  have h : (initialOK (boxAt 12 88) (cachedGrid 12 88) base12_88 &&
      basicTree 12 88 base12_88) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_88 : Prepared 12 88 := Or.inr ⟨base12_88,init12_88⟩
def base12_89 : Nat := baseWord 12 89
theorem init12_89 : initialOK (boxAt 12 89) (cachedGrid 12 89) base12_89 = true ∧
    basicTree 12 89 base12_89 = true := by
  have h : (initialOK (boxAt 12 89) (cachedGrid 12 89) base12_89 &&
      basicTree 12 89 base12_89) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_89 : Prepared 12 89 := Or.inr ⟨base12_89,init12_89⟩
def base12_90 : Nat := baseWord 12 90
theorem init12_90 : initialOK (boxAt 12 90) (cachedGrid 12 90) base12_90 = true ∧
    basicTree 12 90 base12_90 = true := by
  have h : (initialOK (boxAt 12 90) (cachedGrid 12 90) base12_90 &&
      basicTree 12 90 base12_90) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_90 : Prepared 12 90 := Or.inr ⟨base12_90,init12_90⟩
def base12_91 : Nat := baseWord 12 91
theorem init12_91 : initialOK (boxAt 12 91) (cachedGrid 12 91) base12_91 = true ∧
    basicTree 12 91 base12_91 = true := by
  have h : (initialOK (boxAt 12 91) (cachedGrid 12 91) base12_91 &&
      basicTree 12 91 base12_91) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_91 : Prepared 12 91 := Or.inr ⟨base12_91,init12_91⟩
def base12_92 : Nat := baseWord 12 92
theorem init12_92 : initialOK (boxAt 12 92) (cachedGrid 12 92) base12_92 = true ∧
    basicTree 12 92 base12_92 = true := by
  have h : (initialOK (boxAt 12 92) (cachedGrid 12 92) base12_92 &&
      basicTree 12 92 base12_92) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_92 : Prepared 12 92 := Or.inr ⟨base12_92,init12_92⟩
def base12_93 : Nat := baseWord 12 93
theorem init12_93 : initialOK (boxAt 12 93) (cachedGrid 12 93) base12_93 = true ∧
    basicTree 12 93 base12_93 = true := by
  have h : (initialOK (boxAt 12 93) (cachedGrid 12 93) base12_93 &&
      basicTree 12 93 base12_93) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_93 : Prepared 12 93 := Or.inr ⟨base12_93,init12_93⟩
def base12_94 : Nat := baseWord 12 94
theorem init12_94 : initialOK (boxAt 12 94) (cachedGrid 12 94) base12_94 = true ∧
    basicTree 12 94 base12_94 = true := by
  have h : (initialOK (boxAt 12 94) (cachedGrid 12 94) base12_94 &&
      basicTree 12 94 base12_94) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_94 : Prepared 12 94 := Or.inr ⟨base12_94,init12_94⟩
def base12_95 : Nat := baseWord 12 95
theorem init12_95 : initialOK (boxAt 12 95) (cachedGrid 12 95) base12_95 = true ∧
    basicTree 12 95 base12_95 = true := by
  have h : (initialOK (boxAt 12 95) (cachedGrid 12 95) base12_95 &&
      basicTree 12 95 base12_95) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_95 : Prepared 12 95 := Or.inr ⟨base12_95,init12_95⟩

end Stage8Universal.D512
