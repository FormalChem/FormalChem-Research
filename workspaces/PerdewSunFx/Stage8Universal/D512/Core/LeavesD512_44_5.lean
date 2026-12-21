import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base44_80 : Nat := baseWord 44 80
theorem init44_80 : initialOK (boxAt 44 80) (cachedGrid 44 80) base44_80 = true ∧
    basicTree 44 80 base44_80 = true := by
  have h : (initialOK (boxAt 44 80) (cachedGrid 44 80) base44_80 &&
      basicTree 44 80 base44_80) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_80 : Prepared 44 80 := Or.inr ⟨base44_80,init44_80⟩
def base44_81 : Nat := baseWord 44 81
theorem init44_81 : initialOK (boxAt 44 81) (cachedGrid 44 81) base44_81 = true ∧
    basicTree 44 81 base44_81 = true := by
  have h : (initialOK (boxAt 44 81) (cachedGrid 44 81) base44_81 &&
      basicTree 44 81 base44_81) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_81 : Prepared 44 81 := Or.inr ⟨base44_81,init44_81⟩
def base44_82 : Nat := baseWord 44 82
theorem init44_82 : initialOK (boxAt 44 82) (cachedGrid 44 82) base44_82 = true ∧
    basicTree 44 82 base44_82 = true := by
  have h : (initialOK (boxAt 44 82) (cachedGrid 44 82) base44_82 &&
      basicTree 44 82 base44_82) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_82 : Prepared 44 82 := Or.inr ⟨base44_82,init44_82⟩
def base44_83 : Nat := baseWord 44 83
theorem init44_83 : initialOK (boxAt 44 83) (cachedGrid 44 83) base44_83 = true ∧
    basicTree 44 83 base44_83 = true := by
  have h : (initialOK (boxAt 44 83) (cachedGrid 44 83) base44_83 &&
      basicTree 44 83 base44_83) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_83 : Prepared 44 83 := Or.inr ⟨base44_83,init44_83⟩
def base44_84 : Nat := baseWord 44 84
theorem init44_84 : initialOK (boxAt 44 84) (cachedGrid 44 84) base44_84 = true ∧
    basicTree 44 84 base44_84 = true := by
  have h : (initialOK (boxAt 44 84) (cachedGrid 44 84) base44_84 &&
      basicTree 44 84 base44_84) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_84 : Prepared 44 84 := Or.inr ⟨base44_84,init44_84⟩
def base44_85 : Nat := baseWord 44 85
theorem init44_85 : initialOK (boxAt 44 85) (cachedGrid 44 85) base44_85 = true ∧
    basicTree 44 85 base44_85 = true := by
  have h : (initialOK (boxAt 44 85) (cachedGrid 44 85) base44_85 &&
      basicTree 44 85 base44_85) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_85 : Prepared 44 85 := Or.inr ⟨base44_85,init44_85⟩
def base44_86 : Nat := baseWord 44 86
theorem init44_86 : initialOK (boxAt 44 86) (cachedGrid 44 86) base44_86 = true ∧
    basicTree 44 86 base44_86 = true := by
  have h : (initialOK (boxAt 44 86) (cachedGrid 44 86) base44_86 &&
      basicTree 44 86 base44_86) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_86 : Prepared 44 86 := Or.inr ⟨base44_86,init44_86⟩
def base44_87 : Nat := baseWord 44 87
theorem init44_87 : initialOK (boxAt 44 87) (cachedGrid 44 87) base44_87 = true ∧
    basicTree 44 87 base44_87 = true := by
  have h : (initialOK (boxAt 44 87) (cachedGrid 44 87) base44_87 &&
      basicTree 44 87 base44_87) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_87 : Prepared 44 87 := Or.inr ⟨base44_87,init44_87⟩
def base44_88 : Nat := baseWord 44 88
theorem init44_88 : initialOK (boxAt 44 88) (cachedGrid 44 88) base44_88 = true ∧
    basicTree 44 88 base44_88 = true := by
  have h : (initialOK (boxAt 44 88) (cachedGrid 44 88) base44_88 &&
      basicTree 44 88 base44_88) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_88 : Prepared 44 88 := Or.inr ⟨base44_88,init44_88⟩
def base44_89 : Nat := baseWord 44 89
theorem init44_89 : initialOK (boxAt 44 89) (cachedGrid 44 89) base44_89 = true ∧
    basicTree 44 89 base44_89 = true := by
  have h : (initialOK (boxAt 44 89) (cachedGrid 44 89) base44_89 &&
      basicTree 44 89 base44_89) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_89 : Prepared 44 89 := Or.inr ⟨base44_89,init44_89⟩
def base44_90 : Nat := baseWord 44 90
theorem init44_90 : initialOK (boxAt 44 90) (cachedGrid 44 90) base44_90 = true ∧
    basicTree 44 90 base44_90 = true := by
  have h : (initialOK (boxAt 44 90) (cachedGrid 44 90) base44_90 &&
      basicTree 44 90 base44_90) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_90 : Prepared 44 90 := Or.inr ⟨base44_90,init44_90⟩
def base44_91 : Nat := baseWord 44 91
theorem init44_91 : initialOK (boxAt 44 91) (cachedGrid 44 91) base44_91 = true ∧
    basicTree 44 91 base44_91 = true := by
  have h : (initialOK (boxAt 44 91) (cachedGrid 44 91) base44_91 &&
      basicTree 44 91 base44_91) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_91 : Prepared 44 91 := Or.inr ⟨base44_91,init44_91⟩
def base44_92 : Nat := baseWord 44 92
theorem init44_92 : initialOK (boxAt 44 92) (cachedGrid 44 92) base44_92 = true ∧
    basicTree 44 92 base44_92 = true := by
  have h : (initialOK (boxAt 44 92) (cachedGrid 44 92) base44_92 &&
      basicTree 44 92 base44_92) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 92 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_92 : Prepared 44 92 := Or.inr ⟨base44_92,init44_92⟩
def base44_93 : Nat := baseWord 44 93
theorem init44_93 : initialOK (boxAt 44 93) (cachedGrid 44 93) base44_93 = true ∧
    basicTree 44 93 base44_93 = true := by
  have h : (initialOK (boxAt 44 93) (cachedGrid 44 93) base44_93 &&
      basicTree 44 93 base44_93) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 93 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_93 : Prepared 44 93 := Or.inr ⟨base44_93,init44_93⟩
def base44_94 : Nat := baseWord 44 94
theorem init44_94 : initialOK (boxAt 44 94) (cachedGrid 44 94) base44_94 = true ∧
    basicTree 44 94 base44_94 = true := by
  have h : (initialOK (boxAt 44 94) (cachedGrid 44 94) base44_94 &&
      basicTree 44 94 base44_94) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 94 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_94 : Prepared 44 94 := Or.inr ⟨base44_94,init44_94⟩
def base44_95 : Nat := baseWord 44 95
theorem init44_95 : initialOK (boxAt 44 95) (cachedGrid 44 95) base44_95 = true ∧
    basicTree 44 95 base44_95 = true := by
  have h : (initialOK (boxAt 44 95) (cachedGrid 44 95) base44_95 &&
      basicTree 44 95 base44_95) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 95 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_95 : Prepared 44 95 := Or.inr ⟨base44_95,init44_95⟩

end Stage8Universal.D512
