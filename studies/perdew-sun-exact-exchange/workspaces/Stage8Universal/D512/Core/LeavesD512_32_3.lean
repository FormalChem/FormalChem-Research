import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base32_48 : Nat := baseWord 32 48
theorem init32_48 : initialOK (boxAt 32 48) (cachedGrid 32 48) base32_48 = true ∧
    basicTree 32 48 base32_48 = true := by
  have h : (initialOK (boxAt 32 48) (cachedGrid 32 48) base32_48 &&
      basicTree 32 48 base32_48) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_48 : Prepared 32 48 := Or.inr ⟨base32_48,init32_48⟩
def base32_49 : Nat := baseWord 32 49
theorem init32_49 : initialOK (boxAt 32 49) (cachedGrid 32 49) base32_49 = true ∧
    basicTree 32 49 base32_49 = true := by
  have h : (initialOK (boxAt 32 49) (cachedGrid 32 49) base32_49 &&
      basicTree 32 49 base32_49) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_49 : Prepared 32 49 := Or.inr ⟨base32_49,init32_49⟩
def base32_50 : Nat := baseWord 32 50
theorem init32_50 : initialOK (boxAt 32 50) (cachedGrid 32 50) base32_50 = true ∧
    basicTree 32 50 base32_50 = true := by
  have h : (initialOK (boxAt 32 50) (cachedGrid 32 50) base32_50 &&
      basicTree 32 50 base32_50) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_50 : Prepared 32 50 := Or.inr ⟨base32_50,init32_50⟩
def base32_51 : Nat := baseWord 32 51
theorem init32_51 : initialOK (boxAt 32 51) (cachedGrid 32 51) base32_51 = true ∧
    basicTree 32 51 base32_51 = true := by
  have h : (initialOK (boxAt 32 51) (cachedGrid 32 51) base32_51 &&
      basicTree 32 51 base32_51) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_51 : Prepared 32 51 := Or.inr ⟨base32_51,init32_51⟩
def base32_52 : Nat := baseWord 32 52
theorem init32_52 : initialOK (boxAt 32 52) (cachedGrid 32 52) base32_52 = true ∧
    basicTree 32 52 base32_52 = true := by
  have h : (initialOK (boxAt 32 52) (cachedGrid 32 52) base32_52 &&
      basicTree 32 52 base32_52) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_52 : Prepared 32 52 := Or.inr ⟨base32_52,init32_52⟩
def base32_53 : Nat := baseWord 32 53
theorem init32_53 : initialOK (boxAt 32 53) (cachedGrid 32 53) base32_53 = true ∧
    basicTree 32 53 base32_53 = true := by
  have h : (initialOK (boxAt 32 53) (cachedGrid 32 53) base32_53 &&
      basicTree 32 53 base32_53) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_53 : Prepared 32 53 := Or.inr ⟨base32_53,init32_53⟩
def base32_54 : Nat := baseWord 32 54
theorem init32_54 : initialOK (boxAt 32 54) (cachedGrid 32 54) base32_54 = true ∧
    basicTree 32 54 base32_54 = true := by
  have h : (initialOK (boxAt 32 54) (cachedGrid 32 54) base32_54 &&
      basicTree 32 54 base32_54) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_54 : Prepared 32 54 := Or.inr ⟨base32_54,init32_54⟩
def base32_55 : Nat := baseWord 32 55
theorem init32_55 : initialOK (boxAt 32 55) (cachedGrid 32 55) base32_55 = true ∧
    basicTree 32 55 base32_55 = true := by
  have h : (initialOK (boxAt 32 55) (cachedGrid 32 55) base32_55 &&
      basicTree 32 55 base32_55) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_55 : Prepared 32 55 := Or.inr ⟨base32_55,init32_55⟩
def base32_56 : Nat := baseWord 32 56
theorem init32_56 : initialOK (boxAt 32 56) (cachedGrid 32 56) base32_56 = true ∧
    basicTree 32 56 base32_56 = true := by
  have h : (initialOK (boxAt 32 56) (cachedGrid 32 56) base32_56 &&
      basicTree 32 56 base32_56) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_56 : Prepared 32 56 := Or.inr ⟨base32_56,init32_56⟩
def base32_57 : Nat := baseWord 32 57
theorem init32_57 : initialOK (boxAt 32 57) (cachedGrid 32 57) base32_57 = true ∧
    basicTree 32 57 base32_57 = true := by
  have h : (initialOK (boxAt 32 57) (cachedGrid 32 57) base32_57 &&
      basicTree 32 57 base32_57) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_57 : Prepared 32 57 := Or.inr ⟨base32_57,init32_57⟩
def base32_58 : Nat := baseWord 32 58
theorem init32_58 : initialOK (boxAt 32 58) (cachedGrid 32 58) base32_58 = true ∧
    basicTree 32 58 base32_58 = true := by
  have h : (initialOK (boxAt 32 58) (cachedGrid 32 58) base32_58 &&
      basicTree 32 58 base32_58) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_58 : Prepared 32 58 := Or.inr ⟨base32_58,init32_58⟩
def base32_59 : Nat := baseWord 32 59
theorem init32_59 : initialOK (boxAt 32 59) (cachedGrid 32 59) base32_59 = true ∧
    basicTree 32 59 base32_59 = true := by
  have h : (initialOK (boxAt 32 59) (cachedGrid 32 59) base32_59 &&
      basicTree 32 59 base32_59) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_59 : Prepared 32 59 := Or.inr ⟨base32_59,init32_59⟩
def base32_60 : Nat := baseWord 32 60
theorem init32_60 : initialOK (boxAt 32 60) (cachedGrid 32 60) base32_60 = true ∧
    basicTree 32 60 base32_60 = true := by
  have h : (initialOK (boxAt 32 60) (cachedGrid 32 60) base32_60 &&
      basicTree 32 60 base32_60) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_60 : Prepared 32 60 := Or.inr ⟨base32_60,init32_60⟩
def base32_61 : Nat := baseWord 32 61
theorem init32_61 : initialOK (boxAt 32 61) (cachedGrid 32 61) base32_61 = true ∧
    basicTree 32 61 base32_61 = true := by
  have h : (initialOK (boxAt 32 61) (cachedGrid 32 61) base32_61 &&
      basicTree 32 61 base32_61) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_61 : Prepared 32 61 := Or.inr ⟨base32_61,init32_61⟩
def base32_62 : Nat := baseWord 32 62
theorem init32_62 : initialOK (boxAt 32 62) (cachedGrid 32 62) base32_62 = true ∧
    basicTree 32 62 base32_62 = true := by
  have h : (initialOK (boxAt 32 62) (cachedGrid 32 62) base32_62 &&
      basicTree 32 62 base32_62) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_62 : Prepared 32 62 := Or.inr ⟨base32_62,init32_62⟩
def base32_63 : Nat := baseWord 32 63
theorem init32_63 : initialOK (boxAt 32 63) (cachedGrid 32 63) base32_63 = true ∧
    basicTree 32 63 base32_63 = true := by
  have h : (initialOK (boxAt 32 63) (cachedGrid 32 63) base32_63 &&
      basicTree 32 63 base32_63) = true := by
    rw [basicTree, treeAt_row 32 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep32_63 : Prepared 32 63 := Or.inr ⟨base32_63,init32_63⟩

end Stage8Universal.D512
