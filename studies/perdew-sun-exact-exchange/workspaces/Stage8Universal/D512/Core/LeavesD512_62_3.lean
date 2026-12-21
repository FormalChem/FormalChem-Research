import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base62_48 : Nat := baseWord 62 48
theorem init62_48 : initialOK (boxAt 62 48) (cachedGrid 62 48) base62_48 = true ∧
    basicTree 62 48 base62_48 = true := by
  have h : (initialOK (boxAt 62 48) (cachedGrid 62 48) base62_48 &&
      basicTree 62 48 base62_48) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_48 : Prepared 62 48 := Or.inr ⟨base62_48,init62_48⟩
def base62_49 : Nat := baseWord 62 49
theorem init62_49 : initialOK (boxAt 62 49) (cachedGrid 62 49) base62_49 = true ∧
    basicTree 62 49 base62_49 = true := by
  have h : (initialOK (boxAt 62 49) (cachedGrid 62 49) base62_49 &&
      basicTree 62 49 base62_49) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_49 : Prepared 62 49 := Or.inr ⟨base62_49,init62_49⟩
def base62_50 : Nat := baseWord 62 50
theorem init62_50 : initialOK (boxAt 62 50) (cachedGrid 62 50) base62_50 = true ∧
    basicTree 62 50 base62_50 = true := by
  have h : (initialOK (boxAt 62 50) (cachedGrid 62 50) base62_50 &&
      basicTree 62 50 base62_50) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_50 : Prepared 62 50 := Or.inr ⟨base62_50,init62_50⟩
def base62_51 : Nat := baseWord 62 51
theorem init62_51 : initialOK (boxAt 62 51) (cachedGrid 62 51) base62_51 = true ∧
    basicTree 62 51 base62_51 = true := by
  have h : (initialOK (boxAt 62 51) (cachedGrid 62 51) base62_51 &&
      basicTree 62 51 base62_51) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_51 : Prepared 62 51 := Or.inr ⟨base62_51,init62_51⟩
def base62_52 : Nat := baseWord 62 52
theorem init62_52 : initialOK (boxAt 62 52) (cachedGrid 62 52) base62_52 = true ∧
    basicTree 62 52 base62_52 = true := by
  have h : (initialOK (boxAt 62 52) (cachedGrid 62 52) base62_52 &&
      basicTree 62 52 base62_52) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_52 : Prepared 62 52 := Or.inr ⟨base62_52,init62_52⟩
def base62_53 : Nat := baseWord 62 53
theorem init62_53 : initialOK (boxAt 62 53) (cachedGrid 62 53) base62_53 = true ∧
    basicTree 62 53 base62_53 = true := by
  have h : (initialOK (boxAt 62 53) (cachedGrid 62 53) base62_53 &&
      basicTree 62 53 base62_53) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_53 : Prepared 62 53 := Or.inr ⟨base62_53,init62_53⟩
def base62_54 : Nat := baseWord 62 54
theorem init62_54 : initialOK (boxAt 62 54) (cachedGrid 62 54) base62_54 = true ∧
    basicTree 62 54 base62_54 = true := by
  have h : (initialOK (boxAt 62 54) (cachedGrid 62 54) base62_54 &&
      basicTree 62 54 base62_54) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_54 : Prepared 62 54 := Or.inr ⟨base62_54,init62_54⟩
def base62_55 : Nat := baseWord 62 55
theorem init62_55 : initialOK (boxAt 62 55) (cachedGrid 62 55) base62_55 = true ∧
    basicTree 62 55 base62_55 = true := by
  have h : (initialOK (boxAt 62 55) (cachedGrid 62 55) base62_55 &&
      basicTree 62 55 base62_55) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_55 : Prepared 62 55 := Or.inr ⟨base62_55,init62_55⟩
def base62_56 : Nat := baseWord 62 56
theorem init62_56 : initialOK (boxAt 62 56) (cachedGrid 62 56) base62_56 = true ∧
    basicTree 62 56 base62_56 = true := by
  have h : (initialOK (boxAt 62 56) (cachedGrid 62 56) base62_56 &&
      basicTree 62 56 base62_56) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_56 : Prepared 62 56 := Or.inr ⟨base62_56,init62_56⟩
def base62_57 : Nat := baseWord 62 57
theorem init62_57 : initialOK (boxAt 62 57) (cachedGrid 62 57) base62_57 = true ∧
    basicTree 62 57 base62_57 = true := by
  have h : (initialOK (boxAt 62 57) (cachedGrid 62 57) base62_57 &&
      basicTree 62 57 base62_57) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_57 : Prepared 62 57 := Or.inr ⟨base62_57,init62_57⟩
def base62_58 : Nat := baseWord 62 58
theorem init62_58 : initialOK (boxAt 62 58) (cachedGrid 62 58) base62_58 = true ∧
    basicTree 62 58 base62_58 = true := by
  have h : (initialOK (boxAt 62 58) (cachedGrid 62 58) base62_58 &&
      basicTree 62 58 base62_58) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_58 : Prepared 62 58 := Or.inr ⟨base62_58,init62_58⟩
def base62_59 : Nat := baseWord 62 59
theorem init62_59 : initialOK (boxAt 62 59) (cachedGrid 62 59) base62_59 = true ∧
    basicTree 62 59 base62_59 = true := by
  have h : (initialOK (boxAt 62 59) (cachedGrid 62 59) base62_59 &&
      basicTree 62 59 base62_59) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_59 : Prepared 62 59 := Or.inr ⟨base62_59,init62_59⟩
def base62_60 : Nat := baseWord 62 60
theorem init62_60 : initialOK (boxAt 62 60) (cachedGrid 62 60) base62_60 = true ∧
    basicTree 62 60 base62_60 = true := by
  have h : (initialOK (boxAt 62 60) (cachedGrid 62 60) base62_60 &&
      basicTree 62 60 base62_60) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_60 : Prepared 62 60 := Or.inr ⟨base62_60,init62_60⟩
def base62_61 : Nat := baseWord 62 61
theorem init62_61 : initialOK (boxAt 62 61) (cachedGrid 62 61) base62_61 = true ∧
    basicTree 62 61 base62_61 = true := by
  have h : (initialOK (boxAt 62 61) (cachedGrid 62 61) base62_61 &&
      basicTree 62 61 base62_61) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_61 : Prepared 62 61 := Or.inr ⟨base62_61,init62_61⟩
def base62_62 : Nat := baseWord 62 62
theorem init62_62 : initialOK (boxAt 62 62) (cachedGrid 62 62) base62_62 = true ∧
    basicTree 62 62 base62_62 = true := by
  have h : (initialOK (boxAt 62 62) (cachedGrid 62 62) base62_62 &&
      basicTree 62 62 base62_62) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_62 : Prepared 62 62 := Or.inr ⟨base62_62,init62_62⟩
def base62_63 : Nat := baseWord 62 63
theorem init62_63 : initialOK (boxAt 62 63) (cachedGrid 62 63) base62_63 = true ∧
    basicTree 62 63 base62_63 = true := by
  have h : (initialOK (boxAt 62 63) (cachedGrid 62 63) base62_63 &&
      basicTree 62 63 base62_63) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_63 : Prepared 62 63 := Or.inr ⟨base62_63,init62_63⟩

end Stage8Universal.D512
