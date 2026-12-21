import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base2_80 : Nat := baseWord 2 80
theorem init2_80 : initialOK (boxAt 2 80) (cachedGrid 2 80) base2_80 = true ∧
    basicTree 2 80 base2_80 = true := by
  have h : (initialOK (boxAt 2 80) (cachedGrid 2 80) base2_80 &&
      basicTree 2 80 base2_80) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_80 : Prepared 2 80 := Or.inr ⟨base2_80,init2_80⟩
def base2_81 : Nat := baseWord 2 81
theorem init2_81 : initialOK (boxAt 2 81) (cachedGrid 2 81) base2_81 = true ∧
    basicTree 2 81 base2_81 = true := by
  have h : (initialOK (boxAt 2 81) (cachedGrid 2 81) base2_81 &&
      basicTree 2 81 base2_81) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_81 : Prepared 2 81 := Or.inr ⟨base2_81,init2_81⟩
def base2_82 : Nat := baseWord 2 82
theorem init2_82 : initialOK (boxAt 2 82) (cachedGrid 2 82) base2_82 = true ∧
    basicTree 2 82 base2_82 = true := by
  have h : (initialOK (boxAt 2 82) (cachedGrid 2 82) base2_82 &&
      basicTree 2 82 base2_82) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_82 : Prepared 2 82 := Or.inr ⟨base2_82,init2_82⟩
def base2_83 : Nat := baseWord 2 83
theorem init2_83 : initialOK (boxAt 2 83) (cachedGrid 2 83) base2_83 = true ∧
    basicTree 2 83 base2_83 = true := by
  have h : (initialOK (boxAt 2 83) (cachedGrid 2 83) base2_83 &&
      basicTree 2 83 base2_83) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_83 : Prepared 2 83 := Or.inr ⟨base2_83,init2_83⟩
def base2_84 : Nat := baseWord 2 84
theorem init2_84 : initialOK (boxAt 2 84) (cachedGrid 2 84) base2_84 = true ∧
    basicTree 2 84 base2_84 = true := by
  have h : (initialOK (boxAt 2 84) (cachedGrid 2 84) base2_84 &&
      basicTree 2 84 base2_84) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_84 : Prepared 2 84 := Or.inr ⟨base2_84,init2_84⟩
def base2_85 : Nat := baseWord 2 85
theorem init2_85 : initialOK (boxAt 2 85) (cachedGrid 2 85) base2_85 = true ∧
    basicTree 2 85 base2_85 = true := by
  have h : (initialOK (boxAt 2 85) (cachedGrid 2 85) base2_85 &&
      basicTree 2 85 base2_85) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_85 : Prepared 2 85 := Or.inr ⟨base2_85,init2_85⟩
def base2_86 : Nat := baseWord 2 86
theorem init2_86 : initialOK (boxAt 2 86) (cachedGrid 2 86) base2_86 = true ∧
    basicTree 2 86 base2_86 = true := by
  have h : (initialOK (boxAt 2 86) (cachedGrid 2 86) base2_86 &&
      basicTree 2 86 base2_86) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_86 : Prepared 2 86 := Or.inr ⟨base2_86,init2_86⟩
def base2_87 : Nat := baseWord 2 87
theorem init2_87 : initialOK (boxAt 2 87) (cachedGrid 2 87) base2_87 = true ∧
    basicTree 2 87 base2_87 = true := by
  have h : (initialOK (boxAt 2 87) (cachedGrid 2 87) base2_87 &&
      basicTree 2 87 base2_87) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_87 : Prepared 2 87 := Or.inr ⟨base2_87,init2_87⟩
def base2_88 : Nat := baseWord 2 88
theorem init2_88 : initialOK (boxAt 2 88) (cachedGrid 2 88) base2_88 = true ∧
    basicTree 2 88 base2_88 = true := by
  have h : (initialOK (boxAt 2 88) (cachedGrid 2 88) base2_88 &&
      basicTree 2 88 base2_88) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_88 : Prepared 2 88 := Or.inr ⟨base2_88,init2_88⟩
def base2_89 : Nat := baseWord 2 89
theorem init2_89 : initialOK (boxAt 2 89) (cachedGrid 2 89) base2_89 = true ∧
    basicTree 2 89 base2_89 = true := by
  have h : (initialOK (boxAt 2 89) (cachedGrid 2 89) base2_89 &&
      basicTree 2 89 base2_89) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_89 : Prepared 2 89 := Or.inr ⟨base2_89,init2_89⟩
def base2_90 : Nat := baseWord 2 90
theorem init2_90 : initialOK (boxAt 2 90) (cachedGrid 2 90) base2_90 = true ∧
    basicTree 2 90 base2_90 = true := by
  have h : (initialOK (boxAt 2 90) (cachedGrid 2 90) base2_90 &&
      basicTree 2 90 base2_90) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_90 : Prepared 2 90 := Or.inr ⟨base2_90,init2_90⟩
def base2_91 : Nat := baseWord 2 91
theorem init2_91 : initialOK (boxAt 2 91) (cachedGrid 2 91) base2_91 = true ∧
    basicTree 2 91 base2_91 = true := by
  have h : (initialOK (boxAt 2 91) (cachedGrid 2 91) base2_91 &&
      basicTree 2 91 base2_91) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_91 : Prepared 2 91 := Or.inr ⟨base2_91,init2_91⟩
def base2_92 : Nat := baseWord 2 92
theorem init2_92 : initialOK (boxAt 2 92) (cachedGrid 2 92) base2_92 = true ∧
    basicTree 2 92 base2_92 = true := by
  have h : (initialOK (boxAt 2 92) (cachedGrid 2 92) base2_92 &&
      basicTree 2 92 base2_92) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_92 : Prepared 2 92 := Or.inr ⟨base2_92,init2_92⟩
def base2_93 : Nat := baseWord 2 93
theorem init2_93 : initialOK (boxAt 2 93) (cachedGrid 2 93) base2_93 = true ∧
    basicTree 2 93 base2_93 = true := by
  have h : (initialOK (boxAt 2 93) (cachedGrid 2 93) base2_93 &&
      basicTree 2 93 base2_93) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_93 : Prepared 2 93 := Or.inr ⟨base2_93,init2_93⟩
def base2_94 : Nat := baseWord 2 94
theorem init2_94 : initialOK (boxAt 2 94) (cachedGrid 2 94) base2_94 = true ∧
    basicTree 2 94 base2_94 = true := by
  have h : (initialOK (boxAt 2 94) (cachedGrid 2 94) base2_94 &&
      basicTree 2 94 base2_94) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_94 : Prepared 2 94 := Or.inr ⟨base2_94,init2_94⟩
def base2_95 : Nat := baseWord 2 95
theorem init2_95 : initialOK (boxAt 2 95) (cachedGrid 2 95) base2_95 = true ∧
    basicTree 2 95 base2_95 = true := by
  have h : (initialOK (boxAt 2 95) (cachedGrid 2 95) base2_95 &&
      basicTree 2 95 base2_95) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_95 : Prepared 2 95 := Or.inr ⟨base2_95,init2_95⟩

end Stage8Universal.D512
