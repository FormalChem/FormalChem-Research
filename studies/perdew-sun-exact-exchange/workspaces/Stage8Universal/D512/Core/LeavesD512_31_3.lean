import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base31_48 : Nat := baseWord 31 48
theorem init31_48 : initialOK (boxAt 31 48) (cachedGrid 31 48) base31_48 = true ∧
    basicTree 31 48 base31_48 = true := by
  have h : (initialOK (boxAt 31 48) (cachedGrid 31 48) base31_48 &&
      basicTree 31 48 base31_48) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_48 : Prepared 31 48 := Or.inr ⟨base31_48,init31_48⟩
def base31_49 : Nat := baseWord 31 49
theorem init31_49 : initialOK (boxAt 31 49) (cachedGrid 31 49) base31_49 = true ∧
    basicTree 31 49 base31_49 = true := by
  have h : (initialOK (boxAt 31 49) (cachedGrid 31 49) base31_49 &&
      basicTree 31 49 base31_49) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_49 : Prepared 31 49 := Or.inr ⟨base31_49,init31_49⟩
def base31_50 : Nat := baseWord 31 50
theorem init31_50 : initialOK (boxAt 31 50) (cachedGrid 31 50) base31_50 = true ∧
    basicTree 31 50 base31_50 = true := by
  have h : (initialOK (boxAt 31 50) (cachedGrid 31 50) base31_50 &&
      basicTree 31 50 base31_50) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_50 : Prepared 31 50 := Or.inr ⟨base31_50,init31_50⟩
def base31_51 : Nat := baseWord 31 51
theorem init31_51 : initialOK (boxAt 31 51) (cachedGrid 31 51) base31_51 = true ∧
    basicTree 31 51 base31_51 = true := by
  have h : (initialOK (boxAt 31 51) (cachedGrid 31 51) base31_51 &&
      basicTree 31 51 base31_51) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_51 : Prepared 31 51 := Or.inr ⟨base31_51,init31_51⟩
def base31_52 : Nat := baseWord 31 52
theorem init31_52 : initialOK (boxAt 31 52) (cachedGrid 31 52) base31_52 = true ∧
    basicTree 31 52 base31_52 = true := by
  have h : (initialOK (boxAt 31 52) (cachedGrid 31 52) base31_52 &&
      basicTree 31 52 base31_52) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_52 : Prepared 31 52 := Or.inr ⟨base31_52,init31_52⟩
def base31_53 : Nat := baseWord 31 53
theorem init31_53 : initialOK (boxAt 31 53) (cachedGrid 31 53) base31_53 = true ∧
    basicTree 31 53 base31_53 = true := by
  have h : (initialOK (boxAt 31 53) (cachedGrid 31 53) base31_53 &&
      basicTree 31 53 base31_53) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_53 : Prepared 31 53 := Or.inr ⟨base31_53,init31_53⟩
def base31_54 : Nat := baseWord 31 54
theorem init31_54 : initialOK (boxAt 31 54) (cachedGrid 31 54) base31_54 = true ∧
    basicTree 31 54 base31_54 = true := by
  have h : (initialOK (boxAt 31 54) (cachedGrid 31 54) base31_54 &&
      basicTree 31 54 base31_54) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_54 : Prepared 31 54 := Or.inr ⟨base31_54,init31_54⟩
def base31_55 : Nat := baseWord 31 55
theorem init31_55 : initialOK (boxAt 31 55) (cachedGrid 31 55) base31_55 = true ∧
    basicTree 31 55 base31_55 = true := by
  have h : (initialOK (boxAt 31 55) (cachedGrid 31 55) base31_55 &&
      basicTree 31 55 base31_55) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_55 : Prepared 31 55 := Or.inr ⟨base31_55,init31_55⟩
def base31_56 : Nat := baseWord 31 56
theorem init31_56 : initialOK (boxAt 31 56) (cachedGrid 31 56) base31_56 = true ∧
    basicTree 31 56 base31_56 = true := by
  have h : (initialOK (boxAt 31 56) (cachedGrid 31 56) base31_56 &&
      basicTree 31 56 base31_56) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_56 : Prepared 31 56 := Or.inr ⟨base31_56,init31_56⟩
def base31_57 : Nat := baseWord 31 57
theorem init31_57 : initialOK (boxAt 31 57) (cachedGrid 31 57) base31_57 = true ∧
    basicTree 31 57 base31_57 = true := by
  have h : (initialOK (boxAt 31 57) (cachedGrid 31 57) base31_57 &&
      basicTree 31 57 base31_57) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_57 : Prepared 31 57 := Or.inr ⟨base31_57,init31_57⟩
def base31_58 : Nat := baseWord 31 58
theorem init31_58 : initialOK (boxAt 31 58) (cachedGrid 31 58) base31_58 = true ∧
    basicTree 31 58 base31_58 = true := by
  have h : (initialOK (boxAt 31 58) (cachedGrid 31 58) base31_58 &&
      basicTree 31 58 base31_58) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_58 : Prepared 31 58 := Or.inr ⟨base31_58,init31_58⟩
def base31_59 : Nat := baseWord 31 59
theorem init31_59 : initialOK (boxAt 31 59) (cachedGrid 31 59) base31_59 = true ∧
    basicTree 31 59 base31_59 = true := by
  have h : (initialOK (boxAt 31 59) (cachedGrid 31 59) base31_59 &&
      basicTree 31 59 base31_59) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_59 : Prepared 31 59 := Or.inr ⟨base31_59,init31_59⟩
def base31_60 : Nat := baseWord 31 60
theorem init31_60 : initialOK (boxAt 31 60) (cachedGrid 31 60) base31_60 = true ∧
    basicTree 31 60 base31_60 = true := by
  have h : (initialOK (boxAt 31 60) (cachedGrid 31 60) base31_60 &&
      basicTree 31 60 base31_60) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_60 : Prepared 31 60 := Or.inr ⟨base31_60,init31_60⟩
def base31_61 : Nat := baseWord 31 61
theorem init31_61 : initialOK (boxAt 31 61) (cachedGrid 31 61) base31_61 = true ∧
    basicTree 31 61 base31_61 = true := by
  have h : (initialOK (boxAt 31 61) (cachedGrid 31 61) base31_61 &&
      basicTree 31 61 base31_61) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_61 : Prepared 31 61 := Or.inr ⟨base31_61,init31_61⟩
def base31_62 : Nat := baseWord 31 62
theorem init31_62 : initialOK (boxAt 31 62) (cachedGrid 31 62) base31_62 = true ∧
    basicTree 31 62 base31_62 = true := by
  have h : (initialOK (boxAt 31 62) (cachedGrid 31 62) base31_62 &&
      basicTree 31 62 base31_62) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_62 : Prepared 31 62 := Or.inr ⟨base31_62,init31_62⟩
def base31_63 : Nat := baseWord 31 63
theorem init31_63 : initialOK (boxAt 31 63) (cachedGrid 31 63) base31_63 = true ∧
    basicTree 31 63 base31_63 = true := by
  have h : (initialOK (boxAt 31 63) (cachedGrid 31 63) base31_63 &&
      basicTree 31 63 base31_63) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_63 : Prepared 31 63 := Or.inr ⟨base31_63,init31_63⟩

end Stage8Universal.D512
