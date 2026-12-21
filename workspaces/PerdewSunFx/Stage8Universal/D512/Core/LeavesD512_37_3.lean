import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base37_48 : Nat := baseWord 37 48
theorem init37_48 : initialOK (boxAt 37 48) (cachedGrid 37 48) base37_48 = true ∧
    basicTree 37 48 base37_48 = true := by
  have h : (initialOK (boxAt 37 48) (cachedGrid 37 48) base37_48 &&
      basicTree 37 48 base37_48) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_48 : Prepared 37 48 := Or.inr ⟨base37_48,init37_48⟩
def base37_49 : Nat := baseWord 37 49
theorem init37_49 : initialOK (boxAt 37 49) (cachedGrid 37 49) base37_49 = true ∧
    basicTree 37 49 base37_49 = true := by
  have h : (initialOK (boxAt 37 49) (cachedGrid 37 49) base37_49 &&
      basicTree 37 49 base37_49) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_49 : Prepared 37 49 := Or.inr ⟨base37_49,init37_49⟩
def base37_50 : Nat := baseWord 37 50
theorem init37_50 : initialOK (boxAt 37 50) (cachedGrid 37 50) base37_50 = true ∧
    basicTree 37 50 base37_50 = true := by
  have h : (initialOK (boxAt 37 50) (cachedGrid 37 50) base37_50 &&
      basicTree 37 50 base37_50) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_50 : Prepared 37 50 := Or.inr ⟨base37_50,init37_50⟩
def base37_51 : Nat := baseWord 37 51
theorem init37_51 : initialOK (boxAt 37 51) (cachedGrid 37 51) base37_51 = true ∧
    basicTree 37 51 base37_51 = true := by
  have h : (initialOK (boxAt 37 51) (cachedGrid 37 51) base37_51 &&
      basicTree 37 51 base37_51) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_51 : Prepared 37 51 := Or.inr ⟨base37_51,init37_51⟩
def base37_52 : Nat := baseWord 37 52
theorem init37_52 : initialOK (boxAt 37 52) (cachedGrid 37 52) base37_52 = true ∧
    basicTree 37 52 base37_52 = true := by
  have h : (initialOK (boxAt 37 52) (cachedGrid 37 52) base37_52 &&
      basicTree 37 52 base37_52) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_52 : Prepared 37 52 := Or.inr ⟨base37_52,init37_52⟩
def base37_53 : Nat := baseWord 37 53
theorem init37_53 : initialOK (boxAt 37 53) (cachedGrid 37 53) base37_53 = true ∧
    basicTree 37 53 base37_53 = true := by
  have h : (initialOK (boxAt 37 53) (cachedGrid 37 53) base37_53 &&
      basicTree 37 53 base37_53) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_53 : Prepared 37 53 := Or.inr ⟨base37_53,init37_53⟩
def base37_54 : Nat := baseWord 37 54
theorem init37_54 : initialOK (boxAt 37 54) (cachedGrid 37 54) base37_54 = true ∧
    basicTree 37 54 base37_54 = true := by
  have h : (initialOK (boxAt 37 54) (cachedGrid 37 54) base37_54 &&
      basicTree 37 54 base37_54) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_54 : Prepared 37 54 := Or.inr ⟨base37_54,init37_54⟩
def base37_55 : Nat := baseWord 37 55
theorem init37_55 : initialOK (boxAt 37 55) (cachedGrid 37 55) base37_55 = true ∧
    basicTree 37 55 base37_55 = true := by
  have h : (initialOK (boxAt 37 55) (cachedGrid 37 55) base37_55 &&
      basicTree 37 55 base37_55) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_55 : Prepared 37 55 := Or.inr ⟨base37_55,init37_55⟩
def base37_56 : Nat := baseWord 37 56
theorem init37_56 : initialOK (boxAt 37 56) (cachedGrid 37 56) base37_56 = true ∧
    basicTree 37 56 base37_56 = true := by
  have h : (initialOK (boxAt 37 56) (cachedGrid 37 56) base37_56 &&
      basicTree 37 56 base37_56) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_56 : Prepared 37 56 := Or.inr ⟨base37_56,init37_56⟩
def base37_57 : Nat := baseWord 37 57
theorem init37_57 : initialOK (boxAt 37 57) (cachedGrid 37 57) base37_57 = true ∧
    basicTree 37 57 base37_57 = true := by
  have h : (initialOK (boxAt 37 57) (cachedGrid 37 57) base37_57 &&
      basicTree 37 57 base37_57) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_57 : Prepared 37 57 := Or.inr ⟨base37_57,init37_57⟩
def base37_58 : Nat := baseWord 37 58
theorem init37_58 : initialOK (boxAt 37 58) (cachedGrid 37 58) base37_58 = true ∧
    basicTree 37 58 base37_58 = true := by
  have h : (initialOK (boxAt 37 58) (cachedGrid 37 58) base37_58 &&
      basicTree 37 58 base37_58) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_58 : Prepared 37 58 := Or.inr ⟨base37_58,init37_58⟩
def base37_59 : Nat := baseWord 37 59
theorem init37_59 : initialOK (boxAt 37 59) (cachedGrid 37 59) base37_59 = true ∧
    basicTree 37 59 base37_59 = true := by
  have h : (initialOK (boxAt 37 59) (cachedGrid 37 59) base37_59 &&
      basicTree 37 59 base37_59) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_59 : Prepared 37 59 := Or.inr ⟨base37_59,init37_59⟩
def base37_60 : Nat := baseWord 37 60
theorem init37_60 : initialOK (boxAt 37 60) (cachedGrid 37 60) base37_60 = true ∧
    basicTree 37 60 base37_60 = true := by
  have h : (initialOK (boxAt 37 60) (cachedGrid 37 60) base37_60 &&
      basicTree 37 60 base37_60) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_60 : Prepared 37 60 := Or.inr ⟨base37_60,init37_60⟩
def base37_61 : Nat := baseWord 37 61
theorem init37_61 : initialOK (boxAt 37 61) (cachedGrid 37 61) base37_61 = true ∧
    basicTree 37 61 base37_61 = true := by
  have h : (initialOK (boxAt 37 61) (cachedGrid 37 61) base37_61 &&
      basicTree 37 61 base37_61) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_61 : Prepared 37 61 := Or.inr ⟨base37_61,init37_61⟩
def base37_62 : Nat := baseWord 37 62
theorem init37_62 : initialOK (boxAt 37 62) (cachedGrid 37 62) base37_62 = true ∧
    basicTree 37 62 base37_62 = true := by
  have h : (initialOK (boxAt 37 62) (cachedGrid 37 62) base37_62 &&
      basicTree 37 62 base37_62) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_62 : Prepared 37 62 := Or.inr ⟨base37_62,init37_62⟩
def base37_63 : Nat := baseWord 37 63
theorem init37_63 : initialOK (boxAt 37 63) (cachedGrid 37 63) base37_63 = true ∧
    basicTree 37 63 base37_63 = true := by
  have h : (initialOK (boxAt 37 63) (cachedGrid 37 63) base37_63 &&
      basicTree 37 63 base37_63) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_63 : Prepared 37 63 := Or.inr ⟨base37_63,init37_63⟩

end Stage8Universal.D512
