import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base52_80 : Nat := baseWord 52 80
theorem init52_80 : initialOK (boxAt 52 80) (cachedGrid 52 80) base52_80 = true ∧
    basicTree 52 80 base52_80 = true := by
  have h : (initialOK (boxAt 52 80) (cachedGrid 52 80) base52_80 &&
      basicTree 52 80 base52_80) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 80 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_80 : Prepared 52 80 := Or.inr ⟨base52_80,init52_80⟩
def base52_81 : Nat := baseWord 52 81
theorem init52_81 : initialOK (boxAt 52 81) (cachedGrid 52 81) base52_81 = true ∧
    basicTree 52 81 base52_81 = true := by
  have h : (initialOK (boxAt 52 81) (cachedGrid 52 81) base52_81 &&
      basicTree 52 81 base52_81) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 81 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_81 : Prepared 52 81 := Or.inr ⟨base52_81,init52_81⟩
def base52_82 : Nat := baseWord 52 82
theorem init52_82 : initialOK (boxAt 52 82) (cachedGrid 52 82) base52_82 = true ∧
    basicTree 52 82 base52_82 = true := by
  have h : (initialOK (boxAt 52 82) (cachedGrid 52 82) base52_82 &&
      basicTree 52 82 base52_82) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 82 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_82 : Prepared 52 82 := Or.inr ⟨base52_82,init52_82⟩
def base52_83 : Nat := baseWord 52 83
theorem init52_83 : initialOK (boxAt 52 83) (cachedGrid 52 83) base52_83 = true ∧
    basicTree 52 83 base52_83 = true := by
  have h : (initialOK (boxAt 52 83) (cachedGrid 52 83) base52_83 &&
      basicTree 52 83 base52_83) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 83 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_83 : Prepared 52 83 := Or.inr ⟨base52_83,init52_83⟩
def base52_84 : Nat := baseWord 52 84
theorem init52_84 : initialOK (boxAt 52 84) (cachedGrid 52 84) base52_84 = true ∧
    basicTree 52 84 base52_84 = true := by
  have h : (initialOK (boxAt 52 84) (cachedGrid 52 84) base52_84 &&
      basicTree 52 84 base52_84) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 84 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_84 : Prepared 52 84 := Or.inr ⟨base52_84,init52_84⟩
def base52_85 : Nat := baseWord 52 85
theorem init52_85 : initialOK (boxAt 52 85) (cachedGrid 52 85) base52_85 = true ∧
    basicTree 52 85 base52_85 = true := by
  have h : (initialOK (boxAt 52 85) (cachedGrid 52 85) base52_85 &&
      basicTree 52 85 base52_85) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 85 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_85 : Prepared 52 85 := Or.inr ⟨base52_85,init52_85⟩
def base52_86 : Nat := baseWord 52 86
theorem init52_86 : initialOK (boxAt 52 86) (cachedGrid 52 86) base52_86 = true ∧
    basicTree 52 86 base52_86 = true := by
  have h : (initialOK (boxAt 52 86) (cachedGrid 52 86) base52_86 &&
      basicTree 52 86 base52_86) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 86 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_86 : Prepared 52 86 := Or.inr ⟨base52_86,init52_86⟩
def base52_87 : Nat := baseWord 52 87
theorem init52_87 : initialOK (boxAt 52 87) (cachedGrid 52 87) base52_87 = true ∧
    basicTree 52 87 base52_87 = true := by
  have h : (initialOK (boxAt 52 87) (cachedGrid 52 87) base52_87 &&
      basicTree 52 87 base52_87) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 87 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_87 : Prepared 52 87 := Or.inr ⟨base52_87,init52_87⟩
def base52_88 : Nat := baseWord 52 88
theorem init52_88 : initialOK (boxAt 52 88) (cachedGrid 52 88) base52_88 = true ∧
    basicTree 52 88 base52_88 = true := by
  have h : (initialOK (boxAt 52 88) (cachedGrid 52 88) base52_88 &&
      basicTree 52 88 base52_88) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 88 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_88 : Prepared 52 88 := Or.inr ⟨base52_88,init52_88⟩
def base52_89 : Nat := baseWord 52 89
theorem init52_89 : initialOK (boxAt 52 89) (cachedGrid 52 89) base52_89 = true ∧
    basicTree 52 89 base52_89 = true := by
  have h : (initialOK (boxAt 52 89) (cachedGrid 52 89) base52_89 &&
      basicTree 52 89 base52_89) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 89 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_89 : Prepared 52 89 := Or.inr ⟨base52_89,init52_89⟩
def base52_90 : Nat := baseWord 52 90
theorem init52_90 : initialOK (boxAt 52 90) (cachedGrid 52 90) base52_90 = true ∧
    basicTree 52 90 base52_90 = true := by
  have h : (initialOK (boxAt 52 90) (cachedGrid 52 90) base52_90 &&
      basicTree 52 90 base52_90) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 90 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_90 : Prepared 52 90 := Or.inr ⟨base52_90,init52_90⟩
def base52_91 : Nat := baseWord 52 91
theorem init52_91 : initialOK (boxAt 52 91) (cachedGrid 52 91) base52_91 = true ∧
    basicTree 52 91 base52_91 = true := by
  have h : (initialOK (boxAt 52 91) (cachedGrid 52 91) base52_91 &&
      basicTree 52 91 base52_91) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 91 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_91 : Prepared 52 91 := Or.inr ⟨base52_91,init52_91⟩
theorem prep52_92 : Prepared 52 92 := Or.inl (by decide +kernel)
theorem prep52_93 : Prepared 52 93 := Or.inl (by decide +kernel)
theorem prep52_94 : Prepared 52 94 := Or.inl (by decide +kernel)
theorem prep52_95 : Prepared 52 95 := Or.inl (by decide +kernel)

end Stage8Universal.D512
