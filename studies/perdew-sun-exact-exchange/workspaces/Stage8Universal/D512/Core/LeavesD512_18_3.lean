import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base18_48 : Nat := baseWord 18 48
theorem init18_48 : initialOK (boxAt 18 48) (cachedGrid 18 48) base18_48 = true ∧
    basicTree 18 48 base18_48 = true := by
  have h : (initialOK (boxAt 18 48) (cachedGrid 18 48) base18_48 &&
      basicTree 18 48 base18_48) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_48 : Prepared 18 48 := Or.inr ⟨base18_48,init18_48⟩
def base18_49 : Nat := baseWord 18 49
theorem init18_49 : initialOK (boxAt 18 49) (cachedGrid 18 49) base18_49 = true ∧
    basicTree 18 49 base18_49 = true := by
  have h : (initialOK (boxAt 18 49) (cachedGrid 18 49) base18_49 &&
      basicTree 18 49 base18_49) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_49 : Prepared 18 49 := Or.inr ⟨base18_49,init18_49⟩
def base18_50 : Nat := baseWord 18 50
theorem init18_50 : initialOK (boxAt 18 50) (cachedGrid 18 50) base18_50 = true ∧
    basicTree 18 50 base18_50 = true := by
  have h : (initialOK (boxAt 18 50) (cachedGrid 18 50) base18_50 &&
      basicTree 18 50 base18_50) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_50 : Prepared 18 50 := Or.inr ⟨base18_50,init18_50⟩
def base18_51 : Nat := baseWord 18 51
theorem init18_51 : initialOK (boxAt 18 51) (cachedGrid 18 51) base18_51 = true ∧
    basicTree 18 51 base18_51 = true := by
  have h : (initialOK (boxAt 18 51) (cachedGrid 18 51) base18_51 &&
      basicTree 18 51 base18_51) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_51 : Prepared 18 51 := Or.inr ⟨base18_51,init18_51⟩
def base18_52 : Nat := baseWord 18 52
theorem init18_52 : initialOK (boxAt 18 52) (cachedGrid 18 52) base18_52 = true ∧
    basicTree 18 52 base18_52 = true := by
  have h : (initialOK (boxAt 18 52) (cachedGrid 18 52) base18_52 &&
      basicTree 18 52 base18_52) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_52 : Prepared 18 52 := Or.inr ⟨base18_52,init18_52⟩
def base18_53 : Nat := baseWord 18 53
theorem init18_53 : initialOK (boxAt 18 53) (cachedGrid 18 53) base18_53 = true ∧
    basicTree 18 53 base18_53 = true := by
  have h : (initialOK (boxAt 18 53) (cachedGrid 18 53) base18_53 &&
      basicTree 18 53 base18_53) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_53 : Prepared 18 53 := Or.inr ⟨base18_53,init18_53⟩
def base18_54 : Nat := baseWord 18 54
theorem init18_54 : initialOK (boxAt 18 54) (cachedGrid 18 54) base18_54 = true ∧
    basicTree 18 54 base18_54 = true := by
  have h : (initialOK (boxAt 18 54) (cachedGrid 18 54) base18_54 &&
      basicTree 18 54 base18_54) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_54 : Prepared 18 54 := Or.inr ⟨base18_54,init18_54⟩
def base18_55 : Nat := baseWord 18 55
theorem init18_55 : initialOK (boxAt 18 55) (cachedGrid 18 55) base18_55 = true ∧
    basicTree 18 55 base18_55 = true := by
  have h : (initialOK (boxAt 18 55) (cachedGrid 18 55) base18_55 &&
      basicTree 18 55 base18_55) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_55 : Prepared 18 55 := Or.inr ⟨base18_55,init18_55⟩
def base18_56 : Nat := baseWord 18 56
theorem init18_56 : initialOK (boxAt 18 56) (cachedGrid 18 56) base18_56 = true ∧
    basicTree 18 56 base18_56 = true := by
  have h : (initialOK (boxAt 18 56) (cachedGrid 18 56) base18_56 &&
      basicTree 18 56 base18_56) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_56 : Prepared 18 56 := Or.inr ⟨base18_56,init18_56⟩
def base18_57 : Nat := baseWord 18 57
theorem init18_57 : initialOK (boxAt 18 57) (cachedGrid 18 57) base18_57 = true ∧
    basicTree 18 57 base18_57 = true := by
  have h : (initialOK (boxAt 18 57) (cachedGrid 18 57) base18_57 &&
      basicTree 18 57 base18_57) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_57 : Prepared 18 57 := Or.inr ⟨base18_57,init18_57⟩
def base18_58 : Nat := baseWord 18 58
theorem init18_58 : initialOK (boxAt 18 58) (cachedGrid 18 58) base18_58 = true ∧
    basicTree 18 58 base18_58 = true := by
  have h : (initialOK (boxAt 18 58) (cachedGrid 18 58) base18_58 &&
      basicTree 18 58 base18_58) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_58 : Prepared 18 58 := Or.inr ⟨base18_58,init18_58⟩
def base18_59 : Nat := baseWord 18 59
theorem init18_59 : initialOK (boxAt 18 59) (cachedGrid 18 59) base18_59 = true ∧
    basicTree 18 59 base18_59 = true := by
  have h : (initialOK (boxAt 18 59) (cachedGrid 18 59) base18_59 &&
      basicTree 18 59 base18_59) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_59 : Prepared 18 59 := Or.inr ⟨base18_59,init18_59⟩
def base18_60 : Nat := baseWord 18 60
theorem init18_60 : initialOK (boxAt 18 60) (cachedGrid 18 60) base18_60 = true ∧
    basicTree 18 60 base18_60 = true := by
  have h : (initialOK (boxAt 18 60) (cachedGrid 18 60) base18_60 &&
      basicTree 18 60 base18_60) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_60 : Prepared 18 60 := Or.inr ⟨base18_60,init18_60⟩
def base18_61 : Nat := baseWord 18 61
theorem init18_61 : initialOK (boxAt 18 61) (cachedGrid 18 61) base18_61 = true ∧
    basicTree 18 61 base18_61 = true := by
  have h : (initialOK (boxAt 18 61) (cachedGrid 18 61) base18_61 &&
      basicTree 18 61 base18_61) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_61 : Prepared 18 61 := Or.inr ⟨base18_61,init18_61⟩
def base18_62 : Nat := baseWord 18 62
theorem init18_62 : initialOK (boxAt 18 62) (cachedGrid 18 62) base18_62 = true ∧
    basicTree 18 62 base18_62 = true := by
  have h : (initialOK (boxAt 18 62) (cachedGrid 18 62) base18_62 &&
      basicTree 18 62 base18_62) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_62 : Prepared 18 62 := Or.inr ⟨base18_62,init18_62⟩
def base18_63 : Nat := baseWord 18 63
theorem init18_63 : initialOK (boxAt 18 63) (cachedGrid 18 63) base18_63 = true ∧
    basicTree 18 63 base18_63 = true := by
  have h : (initialOK (boxAt 18 63) (cachedGrid 18 63) base18_63 &&
      basicTree 18 63 base18_63) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_63 : Prepared 18 63 := Or.inr ⟨base18_63,init18_63⟩

end Stage8Universal.D512
