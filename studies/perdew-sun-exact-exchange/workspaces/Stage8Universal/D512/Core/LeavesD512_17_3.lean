import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_48 : Nat := baseWord 17 48
theorem init17_48 : initialOK (boxAt 17 48) (cachedGrid 17 48) base17_48 = true ∧
    basicTree 17 48 base17_48 = true := by
  have h : (initialOK (boxAt 17 48) (cachedGrid 17 48) base17_48 &&
      basicTree 17 48 base17_48) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_48 : Prepared 17 48 := Or.inr ⟨base17_48,init17_48⟩
def base17_49 : Nat := baseWord 17 49
theorem init17_49 : initialOK (boxAt 17 49) (cachedGrid 17 49) base17_49 = true ∧
    basicTree 17 49 base17_49 = true := by
  have h : (initialOK (boxAt 17 49) (cachedGrid 17 49) base17_49 &&
      basicTree 17 49 base17_49) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_49 : Prepared 17 49 := Or.inr ⟨base17_49,init17_49⟩
def base17_50 : Nat := baseWord 17 50
theorem init17_50 : initialOK (boxAt 17 50) (cachedGrid 17 50) base17_50 = true ∧
    basicTree 17 50 base17_50 = true := by
  have h : (initialOK (boxAt 17 50) (cachedGrid 17 50) base17_50 &&
      basicTree 17 50 base17_50) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_50 : Prepared 17 50 := Or.inr ⟨base17_50,init17_50⟩
def base17_51 : Nat := baseWord 17 51
theorem init17_51 : initialOK (boxAt 17 51) (cachedGrid 17 51) base17_51 = true ∧
    basicTree 17 51 base17_51 = true := by
  have h : (initialOK (boxAt 17 51) (cachedGrid 17 51) base17_51 &&
      basicTree 17 51 base17_51) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_51 : Prepared 17 51 := Or.inr ⟨base17_51,init17_51⟩
def base17_52 : Nat := baseWord 17 52
theorem init17_52 : initialOK (boxAt 17 52) (cachedGrid 17 52) base17_52 = true ∧
    basicTree 17 52 base17_52 = true := by
  have h : (initialOK (boxAt 17 52) (cachedGrid 17 52) base17_52 &&
      basicTree 17 52 base17_52) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_52 : Prepared 17 52 := Or.inr ⟨base17_52,init17_52⟩
def base17_53 : Nat := baseWord 17 53
theorem init17_53 : initialOK (boxAt 17 53) (cachedGrid 17 53) base17_53 = true ∧
    basicTree 17 53 base17_53 = true := by
  have h : (initialOK (boxAt 17 53) (cachedGrid 17 53) base17_53 &&
      basicTree 17 53 base17_53) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_53 : Prepared 17 53 := Or.inr ⟨base17_53,init17_53⟩
def base17_54 : Nat := baseWord 17 54
theorem init17_54 : initialOK (boxAt 17 54) (cachedGrid 17 54) base17_54 = true ∧
    basicTree 17 54 base17_54 = true := by
  have h : (initialOK (boxAt 17 54) (cachedGrid 17 54) base17_54 &&
      basicTree 17 54 base17_54) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_54 : Prepared 17 54 := Or.inr ⟨base17_54,init17_54⟩
def base17_55 : Nat := baseWord 17 55
theorem init17_55 : initialOK (boxAt 17 55) (cachedGrid 17 55) base17_55 = true ∧
    basicTree 17 55 base17_55 = true := by
  have h : (initialOK (boxAt 17 55) (cachedGrid 17 55) base17_55 &&
      basicTree 17 55 base17_55) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_55 : Prepared 17 55 := Or.inr ⟨base17_55,init17_55⟩
def base17_56 : Nat := baseWord 17 56
theorem init17_56 : initialOK (boxAt 17 56) (cachedGrid 17 56) base17_56 = true ∧
    basicTree 17 56 base17_56 = true := by
  have h : (initialOK (boxAt 17 56) (cachedGrid 17 56) base17_56 &&
      basicTree 17 56 base17_56) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_56 : Prepared 17 56 := Or.inr ⟨base17_56,init17_56⟩
def base17_57 : Nat := baseWord 17 57
theorem init17_57 : initialOK (boxAt 17 57) (cachedGrid 17 57) base17_57 = true ∧
    basicTree 17 57 base17_57 = true := by
  have h : (initialOK (boxAt 17 57) (cachedGrid 17 57) base17_57 &&
      basicTree 17 57 base17_57) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_57 : Prepared 17 57 := Or.inr ⟨base17_57,init17_57⟩
def base17_58 : Nat := baseWord 17 58
theorem init17_58 : initialOK (boxAt 17 58) (cachedGrid 17 58) base17_58 = true ∧
    basicTree 17 58 base17_58 = true := by
  have h : (initialOK (boxAt 17 58) (cachedGrid 17 58) base17_58 &&
      basicTree 17 58 base17_58) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_58 : Prepared 17 58 := Or.inr ⟨base17_58,init17_58⟩
def base17_59 : Nat := baseWord 17 59
theorem init17_59 : initialOK (boxAt 17 59) (cachedGrid 17 59) base17_59 = true ∧
    basicTree 17 59 base17_59 = true := by
  have h : (initialOK (boxAt 17 59) (cachedGrid 17 59) base17_59 &&
      basicTree 17 59 base17_59) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_59 : Prepared 17 59 := Or.inr ⟨base17_59,init17_59⟩
def base17_60 : Nat := baseWord 17 60
theorem init17_60 : initialOK (boxAt 17 60) (cachedGrid 17 60) base17_60 = true ∧
    basicTree 17 60 base17_60 = true := by
  have h : (initialOK (boxAt 17 60) (cachedGrid 17 60) base17_60 &&
      basicTree 17 60 base17_60) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_60 : Prepared 17 60 := Or.inr ⟨base17_60,init17_60⟩
def base17_61 : Nat := baseWord 17 61
theorem init17_61 : initialOK (boxAt 17 61) (cachedGrid 17 61) base17_61 = true ∧
    basicTree 17 61 base17_61 = true := by
  have h : (initialOK (boxAt 17 61) (cachedGrid 17 61) base17_61 &&
      basicTree 17 61 base17_61) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_61 : Prepared 17 61 := Or.inr ⟨base17_61,init17_61⟩
def base17_62 : Nat := baseWord 17 62
theorem init17_62 : initialOK (boxAt 17 62) (cachedGrid 17 62) base17_62 = true ∧
    basicTree 17 62 base17_62 = true := by
  have h : (initialOK (boxAt 17 62) (cachedGrid 17 62) base17_62 &&
      basicTree 17 62 base17_62) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_62 : Prepared 17 62 := Or.inr ⟨base17_62,init17_62⟩
def base17_63 : Nat := baseWord 17 63
theorem init17_63 : initialOK (boxAt 17 63) (cachedGrid 17 63) base17_63 = true ∧
    basicTree 17 63 base17_63 = true := by
  have h : (initialOK (boxAt 17 63) (cachedGrid 17 63) base17_63 &&
      basicTree 17 63 base17_63) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_63 : Prepared 17 63 := Or.inr ⟨base17_63,init17_63⟩

end Stage8Universal.D512
