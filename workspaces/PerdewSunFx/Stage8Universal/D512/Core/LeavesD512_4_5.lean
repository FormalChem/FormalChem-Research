import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_80 : Nat := baseWord 4 80
theorem init4_80 : initialOK (boxAt 4 80) (cachedGrid 4 80) base4_80 = true ∧
    basicTree 4 80 base4_80 = true := by
  have h : (initialOK (boxAt 4 80) (cachedGrid 4 80) base4_80 &&
      basicTree 4 80 base4_80) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_80 : Prepared 4 80 := Or.inr ⟨base4_80,init4_80⟩
def base4_81 : Nat := baseWord 4 81
theorem init4_81 : initialOK (boxAt 4 81) (cachedGrid 4 81) base4_81 = true ∧
    basicTree 4 81 base4_81 = true := by
  have h : (initialOK (boxAt 4 81) (cachedGrid 4 81) base4_81 &&
      basicTree 4 81 base4_81) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_81 : Prepared 4 81 := Or.inr ⟨base4_81,init4_81⟩
def base4_82 : Nat := baseWord 4 82
theorem init4_82 : initialOK (boxAt 4 82) (cachedGrid 4 82) base4_82 = true ∧
    basicTree 4 82 base4_82 = true := by
  have h : (initialOK (boxAt 4 82) (cachedGrid 4 82) base4_82 &&
      basicTree 4 82 base4_82) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_82 : Prepared 4 82 := Or.inr ⟨base4_82,init4_82⟩
def base4_83 : Nat := baseWord 4 83
theorem init4_83 : initialOK (boxAt 4 83) (cachedGrid 4 83) base4_83 = true ∧
    basicTree 4 83 base4_83 = true := by
  have h : (initialOK (boxAt 4 83) (cachedGrid 4 83) base4_83 &&
      basicTree 4 83 base4_83) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_83 : Prepared 4 83 := Or.inr ⟨base4_83,init4_83⟩
def base4_84 : Nat := baseWord 4 84
theorem init4_84 : initialOK (boxAt 4 84) (cachedGrid 4 84) base4_84 = true ∧
    basicTree 4 84 base4_84 = true := by
  have h : (initialOK (boxAt 4 84) (cachedGrid 4 84) base4_84 &&
      basicTree 4 84 base4_84) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_84 : Prepared 4 84 := Or.inr ⟨base4_84,init4_84⟩
def base4_85 : Nat := baseWord 4 85
theorem init4_85 : initialOK (boxAt 4 85) (cachedGrid 4 85) base4_85 = true ∧
    basicTree 4 85 base4_85 = true := by
  have h : (initialOK (boxAt 4 85) (cachedGrid 4 85) base4_85 &&
      basicTree 4 85 base4_85) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_85 : Prepared 4 85 := Or.inr ⟨base4_85,init4_85⟩
def base4_86 : Nat := baseWord 4 86
theorem init4_86 : initialOK (boxAt 4 86) (cachedGrid 4 86) base4_86 = true ∧
    basicTree 4 86 base4_86 = true := by
  have h : (initialOK (boxAt 4 86) (cachedGrid 4 86) base4_86 &&
      basicTree 4 86 base4_86) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_86 : Prepared 4 86 := Or.inr ⟨base4_86,init4_86⟩
def base4_87 : Nat := baseWord 4 87
theorem init4_87 : initialOK (boxAt 4 87) (cachedGrid 4 87) base4_87 = true ∧
    basicTree 4 87 base4_87 = true := by
  have h : (initialOK (boxAt 4 87) (cachedGrid 4 87) base4_87 &&
      basicTree 4 87 base4_87) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_87 : Prepared 4 87 := Or.inr ⟨base4_87,init4_87⟩
def base4_88 : Nat := baseWord 4 88
theorem init4_88 : initialOK (boxAt 4 88) (cachedGrid 4 88) base4_88 = true ∧
    basicTree 4 88 base4_88 = true := by
  have h : (initialOK (boxAt 4 88) (cachedGrid 4 88) base4_88 &&
      basicTree 4 88 base4_88) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_88 : Prepared 4 88 := Or.inr ⟨base4_88,init4_88⟩
def base4_89 : Nat := baseWord 4 89
theorem init4_89 : initialOK (boxAt 4 89) (cachedGrid 4 89) base4_89 = true ∧
    basicTree 4 89 base4_89 = true := by
  have h : (initialOK (boxAt 4 89) (cachedGrid 4 89) base4_89 &&
      basicTree 4 89 base4_89) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_89 : Prepared 4 89 := Or.inr ⟨base4_89,init4_89⟩
def base4_90 : Nat := baseWord 4 90
theorem init4_90 : initialOK (boxAt 4 90) (cachedGrid 4 90) base4_90 = true ∧
    basicTree 4 90 base4_90 = true := by
  have h : (initialOK (boxAt 4 90) (cachedGrid 4 90) base4_90 &&
      basicTree 4 90 base4_90) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_90 : Prepared 4 90 := Or.inr ⟨base4_90,init4_90⟩
def base4_91 : Nat := baseWord 4 91
theorem init4_91 : initialOK (boxAt 4 91) (cachedGrid 4 91) base4_91 = true ∧
    basicTree 4 91 base4_91 = true := by
  have h : (initialOK (boxAt 4 91) (cachedGrid 4 91) base4_91 &&
      basicTree 4 91 base4_91) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_91 : Prepared 4 91 := Or.inr ⟨base4_91,init4_91⟩
def base4_92 : Nat := baseWord 4 92
theorem init4_92 : initialOK (boxAt 4 92) (cachedGrid 4 92) base4_92 = true ∧
    basicTree 4 92 base4_92 = true := by
  have h : (initialOK (boxAt 4 92) (cachedGrid 4 92) base4_92 &&
      basicTree 4 92 base4_92) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_92 : Prepared 4 92 := Or.inr ⟨base4_92,init4_92⟩
def base4_93 : Nat := baseWord 4 93
theorem init4_93 : initialOK (boxAt 4 93) (cachedGrid 4 93) base4_93 = true ∧
    basicTree 4 93 base4_93 = true := by
  have h : (initialOK (boxAt 4 93) (cachedGrid 4 93) base4_93 &&
      basicTree 4 93 base4_93) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_93 : Prepared 4 93 := Or.inr ⟨base4_93,init4_93⟩
def base4_94 : Nat := baseWord 4 94
theorem init4_94 : initialOK (boxAt 4 94) (cachedGrid 4 94) base4_94 = true ∧
    basicTree 4 94 base4_94 = true := by
  have h : (initialOK (boxAt 4 94) (cachedGrid 4 94) base4_94 &&
      basicTree 4 94 base4_94) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_94 : Prepared 4 94 := Or.inr ⟨base4_94,init4_94⟩
def base4_95 : Nat := baseWord 4 95
theorem init4_95 : initialOK (boxAt 4 95) (cachedGrid 4 95) base4_95 = true ∧
    basicTree 4 95 base4_95 = true := by
  have h : (initialOK (boxAt 4 95) (cachedGrid 4 95) base4_95 &&
      basicTree 4 95 base4_95) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_95 : Prepared 4 95 := Or.inr ⟨base4_95,init4_95⟩

end Stage8Universal.D512
