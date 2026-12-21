import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base21_48 : Nat := baseWord 21 48
theorem init21_48 : initialOK (boxAt 21 48) (cachedGrid 21 48) base21_48 = true ∧
    basicTree 21 48 base21_48 = true := by
  have h : (initialOK (boxAt 21 48) (cachedGrid 21 48) base21_48 &&
      basicTree 21 48 base21_48) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_48 : Prepared 21 48 := Or.inr ⟨base21_48,init21_48⟩
def base21_49 : Nat := baseWord 21 49
theorem init21_49 : initialOK (boxAt 21 49) (cachedGrid 21 49) base21_49 = true ∧
    basicTree 21 49 base21_49 = true := by
  have h : (initialOK (boxAt 21 49) (cachedGrid 21 49) base21_49 &&
      basicTree 21 49 base21_49) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_49 : Prepared 21 49 := Or.inr ⟨base21_49,init21_49⟩
def base21_50 : Nat := baseWord 21 50
theorem init21_50 : initialOK (boxAt 21 50) (cachedGrid 21 50) base21_50 = true ∧
    basicTree 21 50 base21_50 = true := by
  have h : (initialOK (boxAt 21 50) (cachedGrid 21 50) base21_50 &&
      basicTree 21 50 base21_50) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_50 : Prepared 21 50 := Or.inr ⟨base21_50,init21_50⟩
def base21_51 : Nat := baseWord 21 51
theorem init21_51 : initialOK (boxAt 21 51) (cachedGrid 21 51) base21_51 = true ∧
    basicTree 21 51 base21_51 = true := by
  have h : (initialOK (boxAt 21 51) (cachedGrid 21 51) base21_51 &&
      basicTree 21 51 base21_51) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_51 : Prepared 21 51 := Or.inr ⟨base21_51,init21_51⟩
def base21_52 : Nat := baseWord 21 52
theorem init21_52 : initialOK (boxAt 21 52) (cachedGrid 21 52) base21_52 = true ∧
    basicTree 21 52 base21_52 = true := by
  have h : (initialOK (boxAt 21 52) (cachedGrid 21 52) base21_52 &&
      basicTree 21 52 base21_52) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_52 : Prepared 21 52 := Or.inr ⟨base21_52,init21_52⟩
def base21_53 : Nat := baseWord 21 53
theorem init21_53 : initialOK (boxAt 21 53) (cachedGrid 21 53) base21_53 = true ∧
    basicTree 21 53 base21_53 = true := by
  have h : (initialOK (boxAt 21 53) (cachedGrid 21 53) base21_53 &&
      basicTree 21 53 base21_53) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_53 : Prepared 21 53 := Or.inr ⟨base21_53,init21_53⟩
def base21_54 : Nat := baseWord 21 54
theorem init21_54 : initialOK (boxAt 21 54) (cachedGrid 21 54) base21_54 = true ∧
    basicTree 21 54 base21_54 = true := by
  have h : (initialOK (boxAt 21 54) (cachedGrid 21 54) base21_54 &&
      basicTree 21 54 base21_54) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_54 : Prepared 21 54 := Or.inr ⟨base21_54,init21_54⟩
def base21_55 : Nat := baseWord 21 55
theorem init21_55 : initialOK (boxAt 21 55) (cachedGrid 21 55) base21_55 = true ∧
    basicTree 21 55 base21_55 = true := by
  have h : (initialOK (boxAt 21 55) (cachedGrid 21 55) base21_55 &&
      basicTree 21 55 base21_55) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_55 : Prepared 21 55 := Or.inr ⟨base21_55,init21_55⟩
def base21_56 : Nat := baseWord 21 56
theorem init21_56 : initialOK (boxAt 21 56) (cachedGrid 21 56) base21_56 = true ∧
    basicTree 21 56 base21_56 = true := by
  have h : (initialOK (boxAt 21 56) (cachedGrid 21 56) base21_56 &&
      basicTree 21 56 base21_56) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_56 : Prepared 21 56 := Or.inr ⟨base21_56,init21_56⟩
def base21_57 : Nat := baseWord 21 57
theorem init21_57 : initialOK (boxAt 21 57) (cachedGrid 21 57) base21_57 = true ∧
    basicTree 21 57 base21_57 = true := by
  have h : (initialOK (boxAt 21 57) (cachedGrid 21 57) base21_57 &&
      basicTree 21 57 base21_57) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_57 : Prepared 21 57 := Or.inr ⟨base21_57,init21_57⟩
def base21_58 : Nat := baseWord 21 58
theorem init21_58 : initialOK (boxAt 21 58) (cachedGrid 21 58) base21_58 = true ∧
    basicTree 21 58 base21_58 = true := by
  have h : (initialOK (boxAt 21 58) (cachedGrid 21 58) base21_58 &&
      basicTree 21 58 base21_58) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_58 : Prepared 21 58 := Or.inr ⟨base21_58,init21_58⟩
def base21_59 : Nat := baseWord 21 59
theorem init21_59 : initialOK (boxAt 21 59) (cachedGrid 21 59) base21_59 = true ∧
    basicTree 21 59 base21_59 = true := by
  have h : (initialOK (boxAt 21 59) (cachedGrid 21 59) base21_59 &&
      basicTree 21 59 base21_59) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_59 : Prepared 21 59 := Or.inr ⟨base21_59,init21_59⟩
def base21_60 : Nat := baseWord 21 60
theorem init21_60 : initialOK (boxAt 21 60) (cachedGrid 21 60) base21_60 = true ∧
    basicTree 21 60 base21_60 = true := by
  have h : (initialOK (boxAt 21 60) (cachedGrid 21 60) base21_60 &&
      basicTree 21 60 base21_60) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_60 : Prepared 21 60 := Or.inr ⟨base21_60,init21_60⟩
def base21_61 : Nat := baseWord 21 61
theorem init21_61 : initialOK (boxAt 21 61) (cachedGrid 21 61) base21_61 = true ∧
    basicTree 21 61 base21_61 = true := by
  have h : (initialOK (boxAt 21 61) (cachedGrid 21 61) base21_61 &&
      basicTree 21 61 base21_61) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_61 : Prepared 21 61 := Or.inr ⟨base21_61,init21_61⟩
def base21_62 : Nat := baseWord 21 62
theorem init21_62 : initialOK (boxAt 21 62) (cachedGrid 21 62) base21_62 = true ∧
    basicTree 21 62 base21_62 = true := by
  have h : (initialOK (boxAt 21 62) (cachedGrid 21 62) base21_62 &&
      basicTree 21 62 base21_62) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_62 : Prepared 21 62 := Or.inr ⟨base21_62,init21_62⟩
def base21_63 : Nat := baseWord 21 63
theorem init21_63 : initialOK (boxAt 21 63) (cachedGrid 21 63) base21_63 = true ∧
    basicTree 21 63 base21_63 = true := by
  have h : (initialOK (boxAt 21 63) (cachedGrid 21 63) base21_63 &&
      basicTree 21 63 base21_63) = true := by
    rw [basicTree, treeAt_row 21 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep21_63 : Prepared 21 63 := Or.inr ⟨base21_63,init21_63⟩

end Stage8Universal.D512
