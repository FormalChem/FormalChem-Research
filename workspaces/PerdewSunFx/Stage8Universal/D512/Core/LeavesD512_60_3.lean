import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base60_48 : Nat := baseWord 60 48
theorem init60_48 : initialOK (boxAt 60 48) (cachedGrid 60 48) base60_48 = true ∧
    basicTree 60 48 base60_48 = true := by
  have h : (initialOK (boxAt 60 48) (cachedGrid 60 48) base60_48 &&
      basicTree 60 48 base60_48) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_48 : Prepared 60 48 := Or.inr ⟨base60_48,init60_48⟩
def base60_49 : Nat := baseWord 60 49
theorem init60_49 : initialOK (boxAt 60 49) (cachedGrid 60 49) base60_49 = true ∧
    basicTree 60 49 base60_49 = true := by
  have h : (initialOK (boxAt 60 49) (cachedGrid 60 49) base60_49 &&
      basicTree 60 49 base60_49) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_49 : Prepared 60 49 := Or.inr ⟨base60_49,init60_49⟩
def base60_50 : Nat := baseWord 60 50
theorem init60_50 : initialOK (boxAt 60 50) (cachedGrid 60 50) base60_50 = true ∧
    basicTree 60 50 base60_50 = true := by
  have h : (initialOK (boxAt 60 50) (cachedGrid 60 50) base60_50 &&
      basicTree 60 50 base60_50) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_50 : Prepared 60 50 := Or.inr ⟨base60_50,init60_50⟩
def base60_51 : Nat := baseWord 60 51
theorem init60_51 : initialOK (boxAt 60 51) (cachedGrid 60 51) base60_51 = true ∧
    basicTree 60 51 base60_51 = true := by
  have h : (initialOK (boxAt 60 51) (cachedGrid 60 51) base60_51 &&
      basicTree 60 51 base60_51) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_51 : Prepared 60 51 := Or.inr ⟨base60_51,init60_51⟩
def base60_52 : Nat := baseWord 60 52
theorem init60_52 : initialOK (boxAt 60 52) (cachedGrid 60 52) base60_52 = true ∧
    basicTree 60 52 base60_52 = true := by
  have h : (initialOK (boxAt 60 52) (cachedGrid 60 52) base60_52 &&
      basicTree 60 52 base60_52) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_52 : Prepared 60 52 := Or.inr ⟨base60_52,init60_52⟩
def base60_53 : Nat := baseWord 60 53
theorem init60_53 : initialOK (boxAt 60 53) (cachedGrid 60 53) base60_53 = true ∧
    basicTree 60 53 base60_53 = true := by
  have h : (initialOK (boxAt 60 53) (cachedGrid 60 53) base60_53 &&
      basicTree 60 53 base60_53) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_53 : Prepared 60 53 := Or.inr ⟨base60_53,init60_53⟩
def base60_54 : Nat := baseWord 60 54
theorem init60_54 : initialOK (boxAt 60 54) (cachedGrid 60 54) base60_54 = true ∧
    basicTree 60 54 base60_54 = true := by
  have h : (initialOK (boxAt 60 54) (cachedGrid 60 54) base60_54 &&
      basicTree 60 54 base60_54) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_54 : Prepared 60 54 := Or.inr ⟨base60_54,init60_54⟩
def base60_55 : Nat := baseWord 60 55
theorem init60_55 : initialOK (boxAt 60 55) (cachedGrid 60 55) base60_55 = true ∧
    basicTree 60 55 base60_55 = true := by
  have h : (initialOK (boxAt 60 55) (cachedGrid 60 55) base60_55 &&
      basicTree 60 55 base60_55) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_55 : Prepared 60 55 := Or.inr ⟨base60_55,init60_55⟩
def base60_56 : Nat := baseWord 60 56
theorem init60_56 : initialOK (boxAt 60 56) (cachedGrid 60 56) base60_56 = true ∧
    basicTree 60 56 base60_56 = true := by
  have h : (initialOK (boxAt 60 56) (cachedGrid 60 56) base60_56 &&
      basicTree 60 56 base60_56) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_56 : Prepared 60 56 := Or.inr ⟨base60_56,init60_56⟩
def base60_57 : Nat := baseWord 60 57
theorem init60_57 : initialOK (boxAt 60 57) (cachedGrid 60 57) base60_57 = true ∧
    basicTree 60 57 base60_57 = true := by
  have h : (initialOK (boxAt 60 57) (cachedGrid 60 57) base60_57 &&
      basicTree 60 57 base60_57) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_57 : Prepared 60 57 := Or.inr ⟨base60_57,init60_57⟩
def base60_58 : Nat := baseWord 60 58
theorem init60_58 : initialOK (boxAt 60 58) (cachedGrid 60 58) base60_58 = true ∧
    basicTree 60 58 base60_58 = true := by
  have h : (initialOK (boxAt 60 58) (cachedGrid 60 58) base60_58 &&
      basicTree 60 58 base60_58) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_58 : Prepared 60 58 := Or.inr ⟨base60_58,init60_58⟩
def base60_59 : Nat := baseWord 60 59
theorem init60_59 : initialOK (boxAt 60 59) (cachedGrid 60 59) base60_59 = true ∧
    basicTree 60 59 base60_59 = true := by
  have h : (initialOK (boxAt 60 59) (cachedGrid 60 59) base60_59 &&
      basicTree 60 59 base60_59) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_59 : Prepared 60 59 := Or.inr ⟨base60_59,init60_59⟩
def base60_60 : Nat := baseWord 60 60
theorem init60_60 : initialOK (boxAt 60 60) (cachedGrid 60 60) base60_60 = true ∧
    basicTree 60 60 base60_60 = true := by
  have h : (initialOK (boxAt 60 60) (cachedGrid 60 60) base60_60 &&
      basicTree 60 60 base60_60) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_60 : Prepared 60 60 := Or.inr ⟨base60_60,init60_60⟩
def base60_61 : Nat := baseWord 60 61
theorem init60_61 : initialOK (boxAt 60 61) (cachedGrid 60 61) base60_61 = true ∧
    basicTree 60 61 base60_61 = true := by
  have h : (initialOK (boxAt 60 61) (cachedGrid 60 61) base60_61 &&
      basicTree 60 61 base60_61) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_61 : Prepared 60 61 := Or.inr ⟨base60_61,init60_61⟩
def base60_62 : Nat := baseWord 60 62
theorem init60_62 : initialOK (boxAt 60 62) (cachedGrid 60 62) base60_62 = true ∧
    basicTree 60 62 base60_62 = true := by
  have h : (initialOK (boxAt 60 62) (cachedGrid 60 62) base60_62 &&
      basicTree 60 62 base60_62) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_62 : Prepared 60 62 := Or.inr ⟨base60_62,init60_62⟩
def base60_63 : Nat := baseWord 60 63
theorem init60_63 : initialOK (boxAt 60 63) (cachedGrid 60 63) base60_63 = true ∧
    basicTree 60 63 base60_63 = true := by
  have h : (initialOK (boxAt 60 63) (cachedGrid 60 63) base60_63 &&
      basicTree 60 63 base60_63) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_63 : Prepared 60 63 := Or.inr ⟨base60_63,init60_63⟩

end Stage8Universal.D512
