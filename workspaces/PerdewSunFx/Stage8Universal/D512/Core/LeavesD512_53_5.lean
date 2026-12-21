import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base53_80 : Nat := baseWord 53 80
theorem init53_80 : initialOK (boxAt 53 80) (cachedGrid 53 80) base53_80 = true ∧
    basicTree 53 80 base53_80 = true := by
  have h : (initialOK (boxAt 53 80) (cachedGrid 53 80) base53_80 &&
      basicTree 53 80 base53_80) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_80 : Prepared 53 80 := Or.inr ⟨base53_80,init53_80⟩
def base53_81 : Nat := baseWord 53 81
theorem init53_81 : initialOK (boxAt 53 81) (cachedGrid 53 81) base53_81 = true ∧
    basicTree 53 81 base53_81 = true := by
  have h : (initialOK (boxAt 53 81) (cachedGrid 53 81) base53_81 &&
      basicTree 53 81 base53_81) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_81 : Prepared 53 81 := Or.inr ⟨base53_81,init53_81⟩
def base53_82 : Nat := baseWord 53 82
theorem init53_82 : initialOK (boxAt 53 82) (cachedGrid 53 82) base53_82 = true ∧
    basicTree 53 82 base53_82 = true := by
  have h : (initialOK (boxAt 53 82) (cachedGrid 53 82) base53_82 &&
      basicTree 53 82 base53_82) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_82 : Prepared 53 82 := Or.inr ⟨base53_82,init53_82⟩
def base53_83 : Nat := baseWord 53 83
theorem init53_83 : initialOK (boxAt 53 83) (cachedGrid 53 83) base53_83 = true ∧
    basicTree 53 83 base53_83 = true := by
  have h : (initialOK (boxAt 53 83) (cachedGrid 53 83) base53_83 &&
      basicTree 53 83 base53_83) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_83 : Prepared 53 83 := Or.inr ⟨base53_83,init53_83⟩
def base53_84 : Nat := baseWord 53 84
theorem init53_84 : initialOK (boxAt 53 84) (cachedGrid 53 84) base53_84 = true ∧
    basicTree 53 84 base53_84 = true := by
  have h : (initialOK (boxAt 53 84) (cachedGrid 53 84) base53_84 &&
      basicTree 53 84 base53_84) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_84 : Prepared 53 84 := Or.inr ⟨base53_84,init53_84⟩
def base53_85 : Nat := baseWord 53 85
theorem init53_85 : initialOK (boxAt 53 85) (cachedGrid 53 85) base53_85 = true ∧
    basicTree 53 85 base53_85 = true := by
  have h : (initialOK (boxAt 53 85) (cachedGrid 53 85) base53_85 &&
      basicTree 53 85 base53_85) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_85 : Prepared 53 85 := Or.inr ⟨base53_85,init53_85⟩
def base53_86 : Nat := baseWord 53 86
theorem init53_86 : initialOK (boxAt 53 86) (cachedGrid 53 86) base53_86 = true ∧
    basicTree 53 86 base53_86 = true := by
  have h : (initialOK (boxAt 53 86) (cachedGrid 53 86) base53_86 &&
      basicTree 53 86 base53_86) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_86 : Prepared 53 86 := Or.inr ⟨base53_86,init53_86⟩
def base53_87 : Nat := baseWord 53 87
theorem init53_87 : initialOK (boxAt 53 87) (cachedGrid 53 87) base53_87 = true ∧
    basicTree 53 87 base53_87 = true := by
  have h : (initialOK (boxAt 53 87) (cachedGrid 53 87) base53_87 &&
      basicTree 53 87 base53_87) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_87 : Prepared 53 87 := Or.inr ⟨base53_87,init53_87⟩
def base53_88 : Nat := baseWord 53 88
theorem init53_88 : initialOK (boxAt 53 88) (cachedGrid 53 88) base53_88 = true ∧
    basicTree 53 88 base53_88 = true := by
  have h : (initialOK (boxAt 53 88) (cachedGrid 53 88) base53_88 &&
      basicTree 53 88 base53_88) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_88 : Prepared 53 88 := Or.inr ⟨base53_88,init53_88⟩
def base53_89 : Nat := baseWord 53 89
theorem init53_89 : initialOK (boxAt 53 89) (cachedGrid 53 89) base53_89 = true ∧
    basicTree 53 89 base53_89 = true := by
  have h : (initialOK (boxAt 53 89) (cachedGrid 53 89) base53_89 &&
      basicTree 53 89 base53_89) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_89 : Prepared 53 89 := Or.inr ⟨base53_89,init53_89⟩
def base53_90 : Nat := baseWord 53 90
theorem init53_90 : initialOK (boxAt 53 90) (cachedGrid 53 90) base53_90 = true ∧
    basicTree 53 90 base53_90 = true := by
  have h : (initialOK (boxAt 53 90) (cachedGrid 53 90) base53_90 &&
      basicTree 53 90 base53_90) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_90 : Prepared 53 90 := Or.inr ⟨base53_90,init53_90⟩
theorem prep53_91 : Prepared 53 91 := Or.inl (by decide +kernel)
theorem prep53_92 : Prepared 53 92 := Or.inl (by decide +kernel)
theorem prep53_93 : Prepared 53 93 := Or.inl (by decide +kernel)
theorem prep53_94 : Prepared 53 94 := Or.inl (by decide +kernel)
theorem prep53_95 : Prepared 53 95 := Or.inl (by decide +kernel)

end Stage8Universal.D512
