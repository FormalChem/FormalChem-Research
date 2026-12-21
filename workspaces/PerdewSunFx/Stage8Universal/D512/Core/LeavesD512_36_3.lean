import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base36_48 : Nat := baseWord 36 48
theorem init36_48 : initialOK (boxAt 36 48) (cachedGrid 36 48) base36_48 = true ∧
    basicTree 36 48 base36_48 = true := by
  have h : (initialOK (boxAt 36 48) (cachedGrid 36 48) base36_48 &&
      basicTree 36 48 base36_48) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_48 : Prepared 36 48 := Or.inr ⟨base36_48,init36_48⟩
def base36_49 : Nat := baseWord 36 49
theorem init36_49 : initialOK (boxAt 36 49) (cachedGrid 36 49) base36_49 = true ∧
    basicTree 36 49 base36_49 = true := by
  have h : (initialOK (boxAt 36 49) (cachedGrid 36 49) base36_49 &&
      basicTree 36 49 base36_49) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_49 : Prepared 36 49 := Or.inr ⟨base36_49,init36_49⟩
def base36_50 : Nat := baseWord 36 50
theorem init36_50 : initialOK (boxAt 36 50) (cachedGrid 36 50) base36_50 = true ∧
    basicTree 36 50 base36_50 = true := by
  have h : (initialOK (boxAt 36 50) (cachedGrid 36 50) base36_50 &&
      basicTree 36 50 base36_50) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_50 : Prepared 36 50 := Or.inr ⟨base36_50,init36_50⟩
def base36_51 : Nat := baseWord 36 51
theorem init36_51 : initialOK (boxAt 36 51) (cachedGrid 36 51) base36_51 = true ∧
    basicTree 36 51 base36_51 = true := by
  have h : (initialOK (boxAt 36 51) (cachedGrid 36 51) base36_51 &&
      basicTree 36 51 base36_51) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_51 : Prepared 36 51 := Or.inr ⟨base36_51,init36_51⟩
def base36_52 : Nat := baseWord 36 52
theorem init36_52 : initialOK (boxAt 36 52) (cachedGrid 36 52) base36_52 = true ∧
    basicTree 36 52 base36_52 = true := by
  have h : (initialOK (boxAt 36 52) (cachedGrid 36 52) base36_52 &&
      basicTree 36 52 base36_52) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_52 : Prepared 36 52 := Or.inr ⟨base36_52,init36_52⟩
def base36_53 : Nat := baseWord 36 53
theorem init36_53 : initialOK (boxAt 36 53) (cachedGrid 36 53) base36_53 = true ∧
    basicTree 36 53 base36_53 = true := by
  have h : (initialOK (boxAt 36 53) (cachedGrid 36 53) base36_53 &&
      basicTree 36 53 base36_53) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_53 : Prepared 36 53 := Or.inr ⟨base36_53,init36_53⟩
def base36_54 : Nat := baseWord 36 54
theorem init36_54 : initialOK (boxAt 36 54) (cachedGrid 36 54) base36_54 = true ∧
    basicTree 36 54 base36_54 = true := by
  have h : (initialOK (boxAt 36 54) (cachedGrid 36 54) base36_54 &&
      basicTree 36 54 base36_54) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_54 : Prepared 36 54 := Or.inr ⟨base36_54,init36_54⟩
def base36_55 : Nat := baseWord 36 55
theorem init36_55 : initialOK (boxAt 36 55) (cachedGrid 36 55) base36_55 = true ∧
    basicTree 36 55 base36_55 = true := by
  have h : (initialOK (boxAt 36 55) (cachedGrid 36 55) base36_55 &&
      basicTree 36 55 base36_55) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_55 : Prepared 36 55 := Or.inr ⟨base36_55,init36_55⟩
def base36_56 : Nat := baseWord 36 56
theorem init36_56 : initialOK (boxAt 36 56) (cachedGrid 36 56) base36_56 = true ∧
    basicTree 36 56 base36_56 = true := by
  have h : (initialOK (boxAt 36 56) (cachedGrid 36 56) base36_56 &&
      basicTree 36 56 base36_56) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_56 : Prepared 36 56 := Or.inr ⟨base36_56,init36_56⟩
def base36_57 : Nat := baseWord 36 57
theorem init36_57 : initialOK (boxAt 36 57) (cachedGrid 36 57) base36_57 = true ∧
    basicTree 36 57 base36_57 = true := by
  have h : (initialOK (boxAt 36 57) (cachedGrid 36 57) base36_57 &&
      basicTree 36 57 base36_57) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_57 : Prepared 36 57 := Or.inr ⟨base36_57,init36_57⟩
def base36_58 : Nat := baseWord 36 58
theorem init36_58 : initialOK (boxAt 36 58) (cachedGrid 36 58) base36_58 = true ∧
    basicTree 36 58 base36_58 = true := by
  have h : (initialOK (boxAt 36 58) (cachedGrid 36 58) base36_58 &&
      basicTree 36 58 base36_58) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_58 : Prepared 36 58 := Or.inr ⟨base36_58,init36_58⟩
def base36_59 : Nat := baseWord 36 59
theorem init36_59 : initialOK (boxAt 36 59) (cachedGrid 36 59) base36_59 = true ∧
    basicTree 36 59 base36_59 = true := by
  have h : (initialOK (boxAt 36 59) (cachedGrid 36 59) base36_59 &&
      basicTree 36 59 base36_59) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_59 : Prepared 36 59 := Or.inr ⟨base36_59,init36_59⟩
def base36_60 : Nat := baseWord 36 60
theorem init36_60 : initialOK (boxAt 36 60) (cachedGrid 36 60) base36_60 = true ∧
    basicTree 36 60 base36_60 = true := by
  have h : (initialOK (boxAt 36 60) (cachedGrid 36 60) base36_60 &&
      basicTree 36 60 base36_60) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_60 : Prepared 36 60 := Or.inr ⟨base36_60,init36_60⟩
def base36_61 : Nat := baseWord 36 61
theorem init36_61 : initialOK (boxAt 36 61) (cachedGrid 36 61) base36_61 = true ∧
    basicTree 36 61 base36_61 = true := by
  have h : (initialOK (boxAt 36 61) (cachedGrid 36 61) base36_61 &&
      basicTree 36 61 base36_61) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_61 : Prepared 36 61 := Or.inr ⟨base36_61,init36_61⟩
def base36_62 : Nat := baseWord 36 62
theorem init36_62 : initialOK (boxAt 36 62) (cachedGrid 36 62) base36_62 = true ∧
    basicTree 36 62 base36_62 = true := by
  have h : (initialOK (boxAt 36 62) (cachedGrid 36 62) base36_62 &&
      basicTree 36 62 base36_62) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_62 : Prepared 36 62 := Or.inr ⟨base36_62,init36_62⟩
def base36_63 : Nat := baseWord 36 63
theorem init36_63 : initialOK (boxAt 36 63) (cachedGrid 36 63) base36_63 = true ∧
    basicTree 36 63 base36_63 = true := by
  have h : (initialOK (boxAt 36 63) (cachedGrid 36 63) base36_63 &&
      basicTree 36 63 base36_63) = true := by
    rw [basicTree, treeAt_row 36 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep36_63 : Prepared 36 63 := Or.inr ⟨base36_63,init36_63⟩

end Stage8Universal.D512
