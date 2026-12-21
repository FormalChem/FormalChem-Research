import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_48 : Nat := baseWord 9 48
theorem init9_48 : initialOK (boxAt 9 48) (cachedGrid 9 48) base9_48 = true ∧
    basicTree 9 48 base9_48 = true := by
  have h : (initialOK (boxAt 9 48) (cachedGrid 9 48) base9_48 &&
      basicTree 9 48 base9_48) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_48 : Prepared 9 48 := Or.inr ⟨base9_48,init9_48⟩
def base9_49 : Nat := baseWord 9 49
theorem init9_49 : initialOK (boxAt 9 49) (cachedGrid 9 49) base9_49 = true ∧
    basicTree 9 49 base9_49 = true := by
  have h : (initialOK (boxAt 9 49) (cachedGrid 9 49) base9_49 &&
      basicTree 9 49 base9_49) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_49 : Prepared 9 49 := Or.inr ⟨base9_49,init9_49⟩
def base9_50 : Nat := baseWord 9 50
theorem init9_50 : initialOK (boxAt 9 50) (cachedGrid 9 50) base9_50 = true ∧
    basicTree 9 50 base9_50 = true := by
  have h : (initialOK (boxAt 9 50) (cachedGrid 9 50) base9_50 &&
      basicTree 9 50 base9_50) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_50 : Prepared 9 50 := Or.inr ⟨base9_50,init9_50⟩
def base9_51 : Nat := baseWord 9 51
theorem init9_51 : initialOK (boxAt 9 51) (cachedGrid 9 51) base9_51 = true ∧
    basicTree 9 51 base9_51 = true := by
  have h : (initialOK (boxAt 9 51) (cachedGrid 9 51) base9_51 &&
      basicTree 9 51 base9_51) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_51 : Prepared 9 51 := Or.inr ⟨base9_51,init9_51⟩
def base9_52 : Nat := baseWord 9 52
theorem init9_52 : initialOK (boxAt 9 52) (cachedGrid 9 52) base9_52 = true ∧
    basicTree 9 52 base9_52 = true := by
  have h : (initialOK (boxAt 9 52) (cachedGrid 9 52) base9_52 &&
      basicTree 9 52 base9_52) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_52 : Prepared 9 52 := Or.inr ⟨base9_52,init9_52⟩
def base9_53 : Nat := baseWord 9 53
theorem init9_53 : initialOK (boxAt 9 53) (cachedGrid 9 53) base9_53 = true ∧
    basicTree 9 53 base9_53 = true := by
  have h : (initialOK (boxAt 9 53) (cachedGrid 9 53) base9_53 &&
      basicTree 9 53 base9_53) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_53 : Prepared 9 53 := Or.inr ⟨base9_53,init9_53⟩
def base9_54 : Nat := baseWord 9 54
theorem init9_54 : initialOK (boxAt 9 54) (cachedGrid 9 54) base9_54 = true ∧
    basicTree 9 54 base9_54 = true := by
  have h : (initialOK (boxAt 9 54) (cachedGrid 9 54) base9_54 &&
      basicTree 9 54 base9_54) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_54 : Prepared 9 54 := Or.inr ⟨base9_54,init9_54⟩
def base9_55 : Nat := baseWord 9 55
theorem init9_55 : initialOK (boxAt 9 55) (cachedGrid 9 55) base9_55 = true ∧
    basicTree 9 55 base9_55 = true := by
  have h : (initialOK (boxAt 9 55) (cachedGrid 9 55) base9_55 &&
      basicTree 9 55 base9_55) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_55 : Prepared 9 55 := Or.inr ⟨base9_55,init9_55⟩
def base9_56 : Nat := baseWord 9 56
theorem init9_56 : initialOK (boxAt 9 56) (cachedGrid 9 56) base9_56 = true ∧
    basicTree 9 56 base9_56 = true := by
  have h : (initialOK (boxAt 9 56) (cachedGrid 9 56) base9_56 &&
      basicTree 9 56 base9_56) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_56 : Prepared 9 56 := Or.inr ⟨base9_56,init9_56⟩
def base9_57 : Nat := baseWord 9 57
theorem init9_57 : initialOK (boxAt 9 57) (cachedGrid 9 57) base9_57 = true ∧
    basicTree 9 57 base9_57 = true := by
  have h : (initialOK (boxAt 9 57) (cachedGrid 9 57) base9_57 &&
      basicTree 9 57 base9_57) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_57 : Prepared 9 57 := Or.inr ⟨base9_57,init9_57⟩
def base9_58 : Nat := baseWord 9 58
theorem init9_58 : initialOK (boxAt 9 58) (cachedGrid 9 58) base9_58 = true ∧
    basicTree 9 58 base9_58 = true := by
  have h : (initialOK (boxAt 9 58) (cachedGrid 9 58) base9_58 &&
      basicTree 9 58 base9_58) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_58 : Prepared 9 58 := Or.inr ⟨base9_58,init9_58⟩
def base9_59 : Nat := baseWord 9 59
theorem init9_59 : initialOK (boxAt 9 59) (cachedGrid 9 59) base9_59 = true ∧
    basicTree 9 59 base9_59 = true := by
  have h : (initialOK (boxAt 9 59) (cachedGrid 9 59) base9_59 &&
      basicTree 9 59 base9_59) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_59 : Prepared 9 59 := Or.inr ⟨base9_59,init9_59⟩
def base9_60 : Nat := baseWord 9 60
theorem init9_60 : initialOK (boxAt 9 60) (cachedGrid 9 60) base9_60 = true ∧
    basicTree 9 60 base9_60 = true := by
  have h : (initialOK (boxAt 9 60) (cachedGrid 9 60) base9_60 &&
      basicTree 9 60 base9_60) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_60 : Prepared 9 60 := Or.inr ⟨base9_60,init9_60⟩
def base9_61 : Nat := baseWord 9 61
theorem init9_61 : initialOK (boxAt 9 61) (cachedGrid 9 61) base9_61 = true ∧
    basicTree 9 61 base9_61 = true := by
  have h : (initialOK (boxAt 9 61) (cachedGrid 9 61) base9_61 &&
      basicTree 9 61 base9_61) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_61 : Prepared 9 61 := Or.inr ⟨base9_61,init9_61⟩
def base9_62 : Nat := baseWord 9 62
theorem init9_62 : initialOK (boxAt 9 62) (cachedGrid 9 62) base9_62 = true ∧
    basicTree 9 62 base9_62 = true := by
  have h : (initialOK (boxAt 9 62) (cachedGrid 9 62) base9_62 &&
      basicTree 9 62 base9_62) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_62 : Prepared 9 62 := Or.inr ⟨base9_62,init9_62⟩
def base9_63 : Nat := baseWord 9 63
theorem init9_63 : initialOK (boxAt 9 63) (cachedGrid 9 63) base9_63 = true ∧
    basicTree 9 63 base9_63 = true := by
  have h : (initialOK (boxAt 9 63) (cachedGrid 9 63) base9_63 &&
      basicTree 9 63 base9_63) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_63 : Prepared 9 63 := Or.inr ⟨base9_63,init9_63⟩

end Stage8Universal.D512
