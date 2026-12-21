import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_80 : Nat := baseWord 11 80
theorem init11_80 : initialOK (boxAt 11 80) (cachedGrid 11 80) base11_80 = true ∧
    basicTree 11 80 base11_80 = true := by
  have h : (initialOK (boxAt 11 80) (cachedGrid 11 80) base11_80 &&
      basicTree 11 80 base11_80) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_80 : Prepared 11 80 := Or.inr ⟨base11_80,init11_80⟩
def base11_81 : Nat := baseWord 11 81
theorem init11_81 : initialOK (boxAt 11 81) (cachedGrid 11 81) base11_81 = true ∧
    basicTree 11 81 base11_81 = true := by
  have h : (initialOK (boxAt 11 81) (cachedGrid 11 81) base11_81 &&
      basicTree 11 81 base11_81) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_81 : Prepared 11 81 := Or.inr ⟨base11_81,init11_81⟩
def base11_82 : Nat := baseWord 11 82
theorem init11_82 : initialOK (boxAt 11 82) (cachedGrid 11 82) base11_82 = true ∧
    basicTree 11 82 base11_82 = true := by
  have h : (initialOK (boxAt 11 82) (cachedGrid 11 82) base11_82 &&
      basicTree 11 82 base11_82) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_82 : Prepared 11 82 := Or.inr ⟨base11_82,init11_82⟩
def base11_83 : Nat := baseWord 11 83
theorem init11_83 : initialOK (boxAt 11 83) (cachedGrid 11 83) base11_83 = true ∧
    basicTree 11 83 base11_83 = true := by
  have h : (initialOK (boxAt 11 83) (cachedGrid 11 83) base11_83 &&
      basicTree 11 83 base11_83) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_83 : Prepared 11 83 := Or.inr ⟨base11_83,init11_83⟩
def base11_84 : Nat := baseWord 11 84
theorem init11_84 : initialOK (boxAt 11 84) (cachedGrid 11 84) base11_84 = true ∧
    basicTree 11 84 base11_84 = true := by
  have h : (initialOK (boxAt 11 84) (cachedGrid 11 84) base11_84 &&
      basicTree 11 84 base11_84) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_84 : Prepared 11 84 := Or.inr ⟨base11_84,init11_84⟩
def base11_85 : Nat := baseWord 11 85
theorem init11_85 : initialOK (boxAt 11 85) (cachedGrid 11 85) base11_85 = true ∧
    basicTree 11 85 base11_85 = true := by
  have h : (initialOK (boxAt 11 85) (cachedGrid 11 85) base11_85 &&
      basicTree 11 85 base11_85) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_85 : Prepared 11 85 := Or.inr ⟨base11_85,init11_85⟩
def base11_86 : Nat := baseWord 11 86
theorem init11_86 : initialOK (boxAt 11 86) (cachedGrid 11 86) base11_86 = true ∧
    basicTree 11 86 base11_86 = true := by
  have h : (initialOK (boxAt 11 86) (cachedGrid 11 86) base11_86 &&
      basicTree 11 86 base11_86) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_86 : Prepared 11 86 := Or.inr ⟨base11_86,init11_86⟩
def base11_87 : Nat := baseWord 11 87
theorem init11_87 : initialOK (boxAt 11 87) (cachedGrid 11 87) base11_87 = true ∧
    basicTree 11 87 base11_87 = true := by
  have h : (initialOK (boxAt 11 87) (cachedGrid 11 87) base11_87 &&
      basicTree 11 87 base11_87) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_87 : Prepared 11 87 := Or.inr ⟨base11_87,init11_87⟩
def base11_88 : Nat := baseWord 11 88
theorem init11_88 : initialOK (boxAt 11 88) (cachedGrid 11 88) base11_88 = true ∧
    basicTree 11 88 base11_88 = true := by
  have h : (initialOK (boxAt 11 88) (cachedGrid 11 88) base11_88 &&
      basicTree 11 88 base11_88) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_88 : Prepared 11 88 := Or.inr ⟨base11_88,init11_88⟩
def base11_89 : Nat := baseWord 11 89
theorem init11_89 : initialOK (boxAt 11 89) (cachedGrid 11 89) base11_89 = true ∧
    basicTree 11 89 base11_89 = true := by
  have h : (initialOK (boxAt 11 89) (cachedGrid 11 89) base11_89 &&
      basicTree 11 89 base11_89) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_89 : Prepared 11 89 := Or.inr ⟨base11_89,init11_89⟩
def base11_90 : Nat := baseWord 11 90
theorem init11_90 : initialOK (boxAt 11 90) (cachedGrid 11 90) base11_90 = true ∧
    basicTree 11 90 base11_90 = true := by
  have h : (initialOK (boxAt 11 90) (cachedGrid 11 90) base11_90 &&
      basicTree 11 90 base11_90) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_90 : Prepared 11 90 := Or.inr ⟨base11_90,init11_90⟩
def base11_91 : Nat := baseWord 11 91
theorem init11_91 : initialOK (boxAt 11 91) (cachedGrid 11 91) base11_91 = true ∧
    basicTree 11 91 base11_91 = true := by
  have h : (initialOK (boxAt 11 91) (cachedGrid 11 91) base11_91 &&
      basicTree 11 91 base11_91) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_91 : Prepared 11 91 := Or.inr ⟨base11_91,init11_91⟩
def base11_92 : Nat := baseWord 11 92
theorem init11_92 : initialOK (boxAt 11 92) (cachedGrid 11 92) base11_92 = true ∧
    basicTree 11 92 base11_92 = true := by
  have h : (initialOK (boxAt 11 92) (cachedGrid 11 92) base11_92 &&
      basicTree 11 92 base11_92) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_92 : Prepared 11 92 := Or.inr ⟨base11_92,init11_92⟩
def base11_93 : Nat := baseWord 11 93
theorem init11_93 : initialOK (boxAt 11 93) (cachedGrid 11 93) base11_93 = true ∧
    basicTree 11 93 base11_93 = true := by
  have h : (initialOK (boxAt 11 93) (cachedGrid 11 93) base11_93 &&
      basicTree 11 93 base11_93) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_93 : Prepared 11 93 := Or.inr ⟨base11_93,init11_93⟩
def base11_94 : Nat := baseWord 11 94
theorem init11_94 : initialOK (boxAt 11 94) (cachedGrid 11 94) base11_94 = true ∧
    basicTree 11 94 base11_94 = true := by
  have h : (initialOK (boxAt 11 94) (cachedGrid 11 94) base11_94 &&
      basicTree 11 94 base11_94) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_94 : Prepared 11 94 := Or.inr ⟨base11_94,init11_94⟩
def base11_95 : Nat := baseWord 11 95
theorem init11_95 : initialOK (boxAt 11 95) (cachedGrid 11 95) base11_95 = true ∧
    basicTree 11 95 base11_95 = true := by
  have h : (initialOK (boxAt 11 95) (cachedGrid 11 95) base11_95 &&
      basicTree 11 95 base11_95) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_95 : Prepared 11 95 := Or.inr ⟨base11_95,init11_95⟩

end Stage8Universal.D512
