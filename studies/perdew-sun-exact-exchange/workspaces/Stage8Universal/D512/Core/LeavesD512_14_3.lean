import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base14_48 : Nat := baseWord 14 48
theorem init14_48 : initialOK (boxAt 14 48) (cachedGrid 14 48) base14_48 = true ∧
    basicTree 14 48 base14_48 = true := by
  have h : (initialOK (boxAt 14 48) (cachedGrid 14 48) base14_48 &&
      basicTree 14 48 base14_48) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_48 : Prepared 14 48 := Or.inr ⟨base14_48,init14_48⟩
def base14_49 : Nat := baseWord 14 49
theorem init14_49 : initialOK (boxAt 14 49) (cachedGrid 14 49) base14_49 = true ∧
    basicTree 14 49 base14_49 = true := by
  have h : (initialOK (boxAt 14 49) (cachedGrid 14 49) base14_49 &&
      basicTree 14 49 base14_49) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_49 : Prepared 14 49 := Or.inr ⟨base14_49,init14_49⟩
def base14_50 : Nat := baseWord 14 50
theorem init14_50 : initialOK (boxAt 14 50) (cachedGrid 14 50) base14_50 = true ∧
    basicTree 14 50 base14_50 = true := by
  have h : (initialOK (boxAt 14 50) (cachedGrid 14 50) base14_50 &&
      basicTree 14 50 base14_50) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_50 : Prepared 14 50 := Or.inr ⟨base14_50,init14_50⟩
def base14_51 : Nat := baseWord 14 51
theorem init14_51 : initialOK (boxAt 14 51) (cachedGrid 14 51) base14_51 = true ∧
    basicTree 14 51 base14_51 = true := by
  have h : (initialOK (boxAt 14 51) (cachedGrid 14 51) base14_51 &&
      basicTree 14 51 base14_51) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_51 : Prepared 14 51 := Or.inr ⟨base14_51,init14_51⟩
def base14_52 : Nat := baseWord 14 52
theorem init14_52 : initialOK (boxAt 14 52) (cachedGrid 14 52) base14_52 = true ∧
    basicTree 14 52 base14_52 = true := by
  have h : (initialOK (boxAt 14 52) (cachedGrid 14 52) base14_52 &&
      basicTree 14 52 base14_52) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_52 : Prepared 14 52 := Or.inr ⟨base14_52,init14_52⟩
def base14_53 : Nat := baseWord 14 53
theorem init14_53 : initialOK (boxAt 14 53) (cachedGrid 14 53) base14_53 = true ∧
    basicTree 14 53 base14_53 = true := by
  have h : (initialOK (boxAt 14 53) (cachedGrid 14 53) base14_53 &&
      basicTree 14 53 base14_53) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_53 : Prepared 14 53 := Or.inr ⟨base14_53,init14_53⟩
def base14_54 : Nat := baseWord 14 54
theorem init14_54 : initialOK (boxAt 14 54) (cachedGrid 14 54) base14_54 = true ∧
    basicTree 14 54 base14_54 = true := by
  have h : (initialOK (boxAt 14 54) (cachedGrid 14 54) base14_54 &&
      basicTree 14 54 base14_54) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_54 : Prepared 14 54 := Or.inr ⟨base14_54,init14_54⟩
def base14_55 : Nat := baseWord 14 55
theorem init14_55 : initialOK (boxAt 14 55) (cachedGrid 14 55) base14_55 = true ∧
    basicTree 14 55 base14_55 = true := by
  have h : (initialOK (boxAt 14 55) (cachedGrid 14 55) base14_55 &&
      basicTree 14 55 base14_55) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_55 : Prepared 14 55 := Or.inr ⟨base14_55,init14_55⟩
def base14_56 : Nat := baseWord 14 56
theorem init14_56 : initialOK (boxAt 14 56) (cachedGrid 14 56) base14_56 = true ∧
    basicTree 14 56 base14_56 = true := by
  have h : (initialOK (boxAt 14 56) (cachedGrid 14 56) base14_56 &&
      basicTree 14 56 base14_56) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_56 : Prepared 14 56 := Or.inr ⟨base14_56,init14_56⟩
def base14_57 : Nat := baseWord 14 57
theorem init14_57 : initialOK (boxAt 14 57) (cachedGrid 14 57) base14_57 = true ∧
    basicTree 14 57 base14_57 = true := by
  have h : (initialOK (boxAt 14 57) (cachedGrid 14 57) base14_57 &&
      basicTree 14 57 base14_57) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_57 : Prepared 14 57 := Or.inr ⟨base14_57,init14_57⟩
def base14_58 : Nat := baseWord 14 58
theorem init14_58 : initialOK (boxAt 14 58) (cachedGrid 14 58) base14_58 = true ∧
    basicTree 14 58 base14_58 = true := by
  have h : (initialOK (boxAt 14 58) (cachedGrid 14 58) base14_58 &&
      basicTree 14 58 base14_58) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_58 : Prepared 14 58 := Or.inr ⟨base14_58,init14_58⟩
def base14_59 : Nat := baseWord 14 59
theorem init14_59 : initialOK (boxAt 14 59) (cachedGrid 14 59) base14_59 = true ∧
    basicTree 14 59 base14_59 = true := by
  have h : (initialOK (boxAt 14 59) (cachedGrid 14 59) base14_59 &&
      basicTree 14 59 base14_59) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_59 : Prepared 14 59 := Or.inr ⟨base14_59,init14_59⟩
def base14_60 : Nat := baseWord 14 60
theorem init14_60 : initialOK (boxAt 14 60) (cachedGrid 14 60) base14_60 = true ∧
    basicTree 14 60 base14_60 = true := by
  have h : (initialOK (boxAt 14 60) (cachedGrid 14 60) base14_60 &&
      basicTree 14 60 base14_60) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_60 : Prepared 14 60 := Or.inr ⟨base14_60,init14_60⟩
def base14_61 : Nat := baseWord 14 61
theorem init14_61 : initialOK (boxAt 14 61) (cachedGrid 14 61) base14_61 = true ∧
    basicTree 14 61 base14_61 = true := by
  have h : (initialOK (boxAt 14 61) (cachedGrid 14 61) base14_61 &&
      basicTree 14 61 base14_61) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_61 : Prepared 14 61 := Or.inr ⟨base14_61,init14_61⟩
def base14_62 : Nat := baseWord 14 62
theorem init14_62 : initialOK (boxAt 14 62) (cachedGrid 14 62) base14_62 = true ∧
    basicTree 14 62 base14_62 = true := by
  have h : (initialOK (boxAt 14 62) (cachedGrid 14 62) base14_62 &&
      basicTree 14 62 base14_62) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_62 : Prepared 14 62 := Or.inr ⟨base14_62,init14_62⟩
def base14_63 : Nat := baseWord 14 63
theorem init14_63 : initialOK (boxAt 14 63) (cachedGrid 14 63) base14_63 = true ∧
    basicTree 14 63 base14_63 = true := by
  have h : (initialOK (boxAt 14 63) (cachedGrid 14 63) base14_63 &&
      basicTree 14 63 base14_63) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_63 : Prepared 14 63 := Or.inr ⟨base14_63,init14_63⟩

end Stage8Universal.D512
