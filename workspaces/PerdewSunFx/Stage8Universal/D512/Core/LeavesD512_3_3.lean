import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_48 : Nat := baseWord 3 48
theorem init3_48 : initialOK (boxAt 3 48) (cachedGrid 3 48) base3_48 = true ∧
    basicTree 3 48 base3_48 = true := by
  have h : (initialOK (boxAt 3 48) (cachedGrid 3 48) base3_48 &&
      basicTree 3 48 base3_48) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_48 : Prepared 3 48 := Or.inr ⟨base3_48,init3_48⟩
def base3_49 : Nat := baseWord 3 49
theorem init3_49 : initialOK (boxAt 3 49) (cachedGrid 3 49) base3_49 = true ∧
    basicTree 3 49 base3_49 = true := by
  have h : (initialOK (boxAt 3 49) (cachedGrid 3 49) base3_49 &&
      basicTree 3 49 base3_49) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_49 : Prepared 3 49 := Or.inr ⟨base3_49,init3_49⟩
def base3_50 : Nat := baseWord 3 50
theorem init3_50 : initialOK (boxAt 3 50) (cachedGrid 3 50) base3_50 = true ∧
    basicTree 3 50 base3_50 = true := by
  have h : (initialOK (boxAt 3 50) (cachedGrid 3 50) base3_50 &&
      basicTree 3 50 base3_50) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_50 : Prepared 3 50 := Or.inr ⟨base3_50,init3_50⟩
def base3_51 : Nat := baseWord 3 51
theorem init3_51 : initialOK (boxAt 3 51) (cachedGrid 3 51) base3_51 = true ∧
    basicTree 3 51 base3_51 = true := by
  have h : (initialOK (boxAt 3 51) (cachedGrid 3 51) base3_51 &&
      basicTree 3 51 base3_51) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_51 : Prepared 3 51 := Or.inr ⟨base3_51,init3_51⟩
def base3_52 : Nat := baseWord 3 52
theorem init3_52 : initialOK (boxAt 3 52) (cachedGrid 3 52) base3_52 = true ∧
    basicTree 3 52 base3_52 = true := by
  have h : (initialOK (boxAt 3 52) (cachedGrid 3 52) base3_52 &&
      basicTree 3 52 base3_52) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_52 : Prepared 3 52 := Or.inr ⟨base3_52,init3_52⟩
def base3_53 : Nat := baseWord 3 53
theorem init3_53 : initialOK (boxAt 3 53) (cachedGrid 3 53) base3_53 = true ∧
    basicTree 3 53 base3_53 = true := by
  have h : (initialOK (boxAt 3 53) (cachedGrid 3 53) base3_53 &&
      basicTree 3 53 base3_53) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_53 : Prepared 3 53 := Or.inr ⟨base3_53,init3_53⟩
def base3_54 : Nat := baseWord 3 54
theorem init3_54 : initialOK (boxAt 3 54) (cachedGrid 3 54) base3_54 = true ∧
    basicTree 3 54 base3_54 = true := by
  have h : (initialOK (boxAt 3 54) (cachedGrid 3 54) base3_54 &&
      basicTree 3 54 base3_54) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_54 : Prepared 3 54 := Or.inr ⟨base3_54,init3_54⟩
def base3_55 : Nat := baseWord 3 55
theorem init3_55 : initialOK (boxAt 3 55) (cachedGrid 3 55) base3_55 = true ∧
    basicTree 3 55 base3_55 = true := by
  have h : (initialOK (boxAt 3 55) (cachedGrid 3 55) base3_55 &&
      basicTree 3 55 base3_55) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_55 : Prepared 3 55 := Or.inr ⟨base3_55,init3_55⟩
def base3_56 : Nat := baseWord 3 56
theorem init3_56 : initialOK (boxAt 3 56) (cachedGrid 3 56) base3_56 = true ∧
    basicTree 3 56 base3_56 = true := by
  have h : (initialOK (boxAt 3 56) (cachedGrid 3 56) base3_56 &&
      basicTree 3 56 base3_56) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_56 : Prepared 3 56 := Or.inr ⟨base3_56,init3_56⟩
def base3_57 : Nat := baseWord 3 57
theorem init3_57 : initialOK (boxAt 3 57) (cachedGrid 3 57) base3_57 = true ∧
    basicTree 3 57 base3_57 = true := by
  have h : (initialOK (boxAt 3 57) (cachedGrid 3 57) base3_57 &&
      basicTree 3 57 base3_57) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_57 : Prepared 3 57 := Or.inr ⟨base3_57,init3_57⟩
def base3_58 : Nat := baseWord 3 58
theorem init3_58 : initialOK (boxAt 3 58) (cachedGrid 3 58) base3_58 = true ∧
    basicTree 3 58 base3_58 = true := by
  have h : (initialOK (boxAt 3 58) (cachedGrid 3 58) base3_58 &&
      basicTree 3 58 base3_58) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_58 : Prepared 3 58 := Or.inr ⟨base3_58,init3_58⟩
def base3_59 : Nat := baseWord 3 59
theorem init3_59 : initialOK (boxAt 3 59) (cachedGrid 3 59) base3_59 = true ∧
    basicTree 3 59 base3_59 = true := by
  have h : (initialOK (boxAt 3 59) (cachedGrid 3 59) base3_59 &&
      basicTree 3 59 base3_59) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_59 : Prepared 3 59 := Or.inr ⟨base3_59,init3_59⟩
def base3_60 : Nat := baseWord 3 60
theorem init3_60 : initialOK (boxAt 3 60) (cachedGrid 3 60) base3_60 = true ∧
    basicTree 3 60 base3_60 = true := by
  have h : (initialOK (boxAt 3 60) (cachedGrid 3 60) base3_60 &&
      basicTree 3 60 base3_60) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_60 : Prepared 3 60 := Or.inr ⟨base3_60,init3_60⟩
def base3_61 : Nat := baseWord 3 61
theorem init3_61 : initialOK (boxAt 3 61) (cachedGrid 3 61) base3_61 = true ∧
    basicTree 3 61 base3_61 = true := by
  have h : (initialOK (boxAt 3 61) (cachedGrid 3 61) base3_61 &&
      basicTree 3 61 base3_61) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_61 : Prepared 3 61 := Or.inr ⟨base3_61,init3_61⟩
def base3_62 : Nat := baseWord 3 62
theorem init3_62 : initialOK (boxAt 3 62) (cachedGrid 3 62) base3_62 = true ∧
    basicTree 3 62 base3_62 = true := by
  have h : (initialOK (boxAt 3 62) (cachedGrid 3 62) base3_62 &&
      basicTree 3 62 base3_62) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_62 : Prepared 3 62 := Or.inr ⟨base3_62,init3_62⟩
def base3_63 : Nat := baseWord 3 63
theorem init3_63 : initialOK (boxAt 3 63) (cachedGrid 3 63) base3_63 = true ∧
    basicTree 3 63 base3_63 = true := by
  have h : (initialOK (boxAt 3 63) (cachedGrid 3 63) base3_63 &&
      basicTree 3 63 base3_63) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_63 : Prepared 3 63 := Or.inr ⟨base3_63,init3_63⟩

end Stage8Universal.D512
