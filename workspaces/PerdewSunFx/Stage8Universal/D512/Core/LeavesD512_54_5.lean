import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base54_80 : Nat := baseWord 54 80
theorem init54_80 : initialOK (boxAt 54 80) (cachedGrid 54 80) base54_80 = true ∧
    basicTree 54 80 base54_80 = true := by
  have h : (initialOK (boxAt 54 80) (cachedGrid 54 80) base54_80 &&
      basicTree 54 80 base54_80) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_80 : Prepared 54 80 := Or.inr ⟨base54_80,init54_80⟩
def base54_81 : Nat := baseWord 54 81
theorem init54_81 : initialOK (boxAt 54 81) (cachedGrid 54 81) base54_81 = true ∧
    basicTree 54 81 base54_81 = true := by
  have h : (initialOK (boxAt 54 81) (cachedGrid 54 81) base54_81 &&
      basicTree 54 81 base54_81) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_81 : Prepared 54 81 := Or.inr ⟨base54_81,init54_81⟩
def base54_82 : Nat := baseWord 54 82
theorem init54_82 : initialOK (boxAt 54 82) (cachedGrid 54 82) base54_82 = true ∧
    basicTree 54 82 base54_82 = true := by
  have h : (initialOK (boxAt 54 82) (cachedGrid 54 82) base54_82 &&
      basicTree 54 82 base54_82) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_82 : Prepared 54 82 := Or.inr ⟨base54_82,init54_82⟩
def base54_83 : Nat := baseWord 54 83
theorem init54_83 : initialOK (boxAt 54 83) (cachedGrid 54 83) base54_83 = true ∧
    basicTree 54 83 base54_83 = true := by
  have h : (initialOK (boxAt 54 83) (cachedGrid 54 83) base54_83 &&
      basicTree 54 83 base54_83) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_83 : Prepared 54 83 := Or.inr ⟨base54_83,init54_83⟩
def base54_84 : Nat := baseWord 54 84
theorem init54_84 : initialOK (boxAt 54 84) (cachedGrid 54 84) base54_84 = true ∧
    basicTree 54 84 base54_84 = true := by
  have h : (initialOK (boxAt 54 84) (cachedGrid 54 84) base54_84 &&
      basicTree 54 84 base54_84) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_84 : Prepared 54 84 := Or.inr ⟨base54_84,init54_84⟩
def base54_85 : Nat := baseWord 54 85
theorem init54_85 : initialOK (boxAt 54 85) (cachedGrid 54 85) base54_85 = true ∧
    basicTree 54 85 base54_85 = true := by
  have h : (initialOK (boxAt 54 85) (cachedGrid 54 85) base54_85 &&
      basicTree 54 85 base54_85) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_85 : Prepared 54 85 := Or.inr ⟨base54_85,init54_85⟩
def base54_86 : Nat := baseWord 54 86
theorem init54_86 : initialOK (boxAt 54 86) (cachedGrid 54 86) base54_86 = true ∧
    basicTree 54 86 base54_86 = true := by
  have h : (initialOK (boxAt 54 86) (cachedGrid 54 86) base54_86 &&
      basicTree 54 86 base54_86) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_86 : Prepared 54 86 := Or.inr ⟨base54_86,init54_86⟩
def base54_87 : Nat := baseWord 54 87
theorem init54_87 : initialOK (boxAt 54 87) (cachedGrid 54 87) base54_87 = true ∧
    basicTree 54 87 base54_87 = true := by
  have h : (initialOK (boxAt 54 87) (cachedGrid 54 87) base54_87 &&
      basicTree 54 87 base54_87) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_87 : Prepared 54 87 := Or.inr ⟨base54_87,init54_87⟩
def base54_88 : Nat := baseWord 54 88
theorem init54_88 : initialOK (boxAt 54 88) (cachedGrid 54 88) base54_88 = true ∧
    basicTree 54 88 base54_88 = true := by
  have h : (initialOK (boxAt 54 88) (cachedGrid 54 88) base54_88 &&
      basicTree 54 88 base54_88) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_88 : Prepared 54 88 := Or.inr ⟨base54_88,init54_88⟩
theorem prep54_89 : Prepared 54 89 := Or.inl (by decide +kernel)
theorem prep54_90 : Prepared 54 90 := Or.inl (by decide +kernel)
theorem prep54_91 : Prepared 54 91 := Or.inl (by decide +kernel)
theorem prep54_92 : Prepared 54 92 := Or.inl (by decide +kernel)
theorem prep54_93 : Prepared 54 93 := Or.inl (by decide +kernel)
theorem prep54_94 : Prepared 54 94 := Or.inl (by decide +kernel)
theorem prep54_95 : Prepared 54 95 := Or.inl (by decide +kernel)

end Stage8Universal.D512
