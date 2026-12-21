import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base65_48 : Nat := baseWord 65 48
theorem init65_48 : initialOK (boxAt 65 48) (cachedGrid 65 48) base65_48 = true ∧
    basicTree 65 48 base65_48 = true := by
  have h : (initialOK (boxAt 65 48) (cachedGrid 65 48) base65_48 &&
      basicTree 65 48 base65_48) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_48 : Prepared 65 48 := Or.inr ⟨base65_48,init65_48⟩
def base65_49 : Nat := baseWord 65 49
theorem init65_49 : initialOK (boxAt 65 49) (cachedGrid 65 49) base65_49 = true ∧
    basicTree 65 49 base65_49 = true := by
  have h : (initialOK (boxAt 65 49) (cachedGrid 65 49) base65_49 &&
      basicTree 65 49 base65_49) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_49 : Prepared 65 49 := Or.inr ⟨base65_49,init65_49⟩
def base65_50 : Nat := baseWord 65 50
theorem init65_50 : initialOK (boxAt 65 50) (cachedGrid 65 50) base65_50 = true ∧
    basicTree 65 50 base65_50 = true := by
  have h : (initialOK (boxAt 65 50) (cachedGrid 65 50) base65_50 &&
      basicTree 65 50 base65_50) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_50 : Prepared 65 50 := Or.inr ⟨base65_50,init65_50⟩
def base65_51 : Nat := baseWord 65 51
theorem init65_51 : initialOK (boxAt 65 51) (cachedGrid 65 51) base65_51 = true ∧
    basicTree 65 51 base65_51 = true := by
  have h : (initialOK (boxAt 65 51) (cachedGrid 65 51) base65_51 &&
      basicTree 65 51 base65_51) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_51 : Prepared 65 51 := Or.inr ⟨base65_51,init65_51⟩
def base65_52 : Nat := baseWord 65 52
theorem init65_52 : initialOK (boxAt 65 52) (cachedGrid 65 52) base65_52 = true ∧
    basicTree 65 52 base65_52 = true := by
  have h : (initialOK (boxAt 65 52) (cachedGrid 65 52) base65_52 &&
      basicTree 65 52 base65_52) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_52 : Prepared 65 52 := Or.inr ⟨base65_52,init65_52⟩
def base65_53 : Nat := baseWord 65 53
theorem init65_53 : initialOK (boxAt 65 53) (cachedGrid 65 53) base65_53 = true ∧
    basicTree 65 53 base65_53 = true := by
  have h : (initialOK (boxAt 65 53) (cachedGrid 65 53) base65_53 &&
      basicTree 65 53 base65_53) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_53 : Prepared 65 53 := Or.inr ⟨base65_53,init65_53⟩
def base65_54 : Nat := baseWord 65 54
theorem init65_54 : initialOK (boxAt 65 54) (cachedGrid 65 54) base65_54 = true ∧
    basicTree 65 54 base65_54 = true := by
  have h : (initialOK (boxAt 65 54) (cachedGrid 65 54) base65_54 &&
      basicTree 65 54 base65_54) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_54 : Prepared 65 54 := Or.inr ⟨base65_54,init65_54⟩
def base65_55 : Nat := baseWord 65 55
theorem init65_55 : initialOK (boxAt 65 55) (cachedGrid 65 55) base65_55 = true ∧
    basicTree 65 55 base65_55 = true := by
  have h : (initialOK (boxAt 65 55) (cachedGrid 65 55) base65_55 &&
      basicTree 65 55 base65_55) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_55 : Prepared 65 55 := Or.inr ⟨base65_55,init65_55⟩
def base65_56 : Nat := baseWord 65 56
theorem init65_56 : initialOK (boxAt 65 56) (cachedGrid 65 56) base65_56 = true ∧
    basicTree 65 56 base65_56 = true := by
  have h : (initialOK (boxAt 65 56) (cachedGrid 65 56) base65_56 &&
      basicTree 65 56 base65_56) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_56 : Prepared 65 56 := Or.inr ⟨base65_56,init65_56⟩
def base65_57 : Nat := baseWord 65 57
theorem init65_57 : initialOK (boxAt 65 57) (cachedGrid 65 57) base65_57 = true ∧
    basicTree 65 57 base65_57 = true := by
  have h : (initialOK (boxAt 65 57) (cachedGrid 65 57) base65_57 &&
      basicTree 65 57 base65_57) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_57 : Prepared 65 57 := Or.inr ⟨base65_57,init65_57⟩
def base65_58 : Nat := baseWord 65 58
theorem init65_58 : initialOK (boxAt 65 58) (cachedGrid 65 58) base65_58 = true ∧
    basicTree 65 58 base65_58 = true := by
  have h : (initialOK (boxAt 65 58) (cachedGrid 65 58) base65_58 &&
      basicTree 65 58 base65_58) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_58 : Prepared 65 58 := Or.inr ⟨base65_58,init65_58⟩
def base65_59 : Nat := baseWord 65 59
theorem init65_59 : initialOK (boxAt 65 59) (cachedGrid 65 59) base65_59 = true ∧
    basicTree 65 59 base65_59 = true := by
  have h : (initialOK (boxAt 65 59) (cachedGrid 65 59) base65_59 &&
      basicTree 65 59 base65_59) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_59 : Prepared 65 59 := Or.inr ⟨base65_59,init65_59⟩
def base65_60 : Nat := baseWord 65 60
theorem init65_60 : initialOK (boxAt 65 60) (cachedGrid 65 60) base65_60 = true ∧
    basicTree 65 60 base65_60 = true := by
  have h : (initialOK (boxAt 65 60) (cachedGrid 65 60) base65_60 &&
      basicTree 65 60 base65_60) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_60 : Prepared 65 60 := Or.inr ⟨base65_60,init65_60⟩
def base65_61 : Nat := baseWord 65 61
theorem init65_61 : initialOK (boxAt 65 61) (cachedGrid 65 61) base65_61 = true ∧
    basicTree 65 61 base65_61 = true := by
  have h : (initialOK (boxAt 65 61) (cachedGrid 65 61) base65_61 &&
      basicTree 65 61 base65_61) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_61 : Prepared 65 61 := Or.inr ⟨base65_61,init65_61⟩
theorem prep65_62 : Prepared 65 62 := Or.inl (by decide +kernel)
theorem prep65_63 : Prepared 65 63 := Or.inl (by decide +kernel)

end Stage8Universal.D512
