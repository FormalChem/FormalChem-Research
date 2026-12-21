import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_48 : Nat := baseWord 1 48
theorem init1_48 : initialOK (boxAt 1 48) (cachedGrid 1 48) base1_48 = true ∧
    basicTree 1 48 base1_48 = true := by
  have h : (initialOK (boxAt 1 48) (cachedGrid 1 48) base1_48 &&
      basicTree 1 48 base1_48) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_48 : Prepared 1 48 := Or.inr ⟨base1_48,init1_48⟩
def base1_49 : Nat := baseWord 1 49
theorem init1_49 : initialOK (boxAt 1 49) (cachedGrid 1 49) base1_49 = true ∧
    basicTree 1 49 base1_49 = true := by
  have h : (initialOK (boxAt 1 49) (cachedGrid 1 49) base1_49 &&
      basicTree 1 49 base1_49) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_49 : Prepared 1 49 := Or.inr ⟨base1_49,init1_49⟩
def base1_50 : Nat := baseWord 1 50
theorem init1_50 : initialOK (boxAt 1 50) (cachedGrid 1 50) base1_50 = true ∧
    basicTree 1 50 base1_50 = true := by
  have h : (initialOK (boxAt 1 50) (cachedGrid 1 50) base1_50 &&
      basicTree 1 50 base1_50) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_50 : Prepared 1 50 := Or.inr ⟨base1_50,init1_50⟩
def base1_51 : Nat := baseWord 1 51
theorem init1_51 : initialOK (boxAt 1 51) (cachedGrid 1 51) base1_51 = true ∧
    basicTree 1 51 base1_51 = true := by
  have h : (initialOK (boxAt 1 51) (cachedGrid 1 51) base1_51 &&
      basicTree 1 51 base1_51) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_51 : Prepared 1 51 := Or.inr ⟨base1_51,init1_51⟩
def base1_52 : Nat := baseWord 1 52
theorem init1_52 : initialOK (boxAt 1 52) (cachedGrid 1 52) base1_52 = true ∧
    basicTree 1 52 base1_52 = true := by
  have h : (initialOK (boxAt 1 52) (cachedGrid 1 52) base1_52 &&
      basicTree 1 52 base1_52) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_52 : Prepared 1 52 := Or.inr ⟨base1_52,init1_52⟩
def base1_53 : Nat := baseWord 1 53
theorem init1_53 : initialOK (boxAt 1 53) (cachedGrid 1 53) base1_53 = true ∧
    basicTree 1 53 base1_53 = true := by
  have h : (initialOK (boxAt 1 53) (cachedGrid 1 53) base1_53 &&
      basicTree 1 53 base1_53) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_53 : Prepared 1 53 := Or.inr ⟨base1_53,init1_53⟩
def base1_54 : Nat := baseWord 1 54
theorem init1_54 : initialOK (boxAt 1 54) (cachedGrid 1 54) base1_54 = true ∧
    basicTree 1 54 base1_54 = true := by
  have h : (initialOK (boxAt 1 54) (cachedGrid 1 54) base1_54 &&
      basicTree 1 54 base1_54) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_54 : Prepared 1 54 := Or.inr ⟨base1_54,init1_54⟩
def base1_55 : Nat := baseWord 1 55
theorem init1_55 : initialOK (boxAt 1 55) (cachedGrid 1 55) base1_55 = true ∧
    basicTree 1 55 base1_55 = true := by
  have h : (initialOK (boxAt 1 55) (cachedGrid 1 55) base1_55 &&
      basicTree 1 55 base1_55) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_55 : Prepared 1 55 := Or.inr ⟨base1_55,init1_55⟩
def base1_56 : Nat := baseWord 1 56
theorem init1_56 : initialOK (boxAt 1 56) (cachedGrid 1 56) base1_56 = true ∧
    basicTree 1 56 base1_56 = true := by
  have h : (initialOK (boxAt 1 56) (cachedGrid 1 56) base1_56 &&
      basicTree 1 56 base1_56) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_56 : Prepared 1 56 := Or.inr ⟨base1_56,init1_56⟩
def base1_57 : Nat := baseWord 1 57
theorem init1_57 : initialOK (boxAt 1 57) (cachedGrid 1 57) base1_57 = true ∧
    basicTree 1 57 base1_57 = true := by
  have h : (initialOK (boxAt 1 57) (cachedGrid 1 57) base1_57 &&
      basicTree 1 57 base1_57) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_57 : Prepared 1 57 := Or.inr ⟨base1_57,init1_57⟩
def base1_58 : Nat := baseWord 1 58
theorem init1_58 : initialOK (boxAt 1 58) (cachedGrid 1 58) base1_58 = true ∧
    basicTree 1 58 base1_58 = true := by
  have h : (initialOK (boxAt 1 58) (cachedGrid 1 58) base1_58 &&
      basicTree 1 58 base1_58) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_58 : Prepared 1 58 := Or.inr ⟨base1_58,init1_58⟩
def base1_59 : Nat := baseWord 1 59
theorem init1_59 : initialOK (boxAt 1 59) (cachedGrid 1 59) base1_59 = true ∧
    basicTree 1 59 base1_59 = true := by
  have h : (initialOK (boxAt 1 59) (cachedGrid 1 59) base1_59 &&
      basicTree 1 59 base1_59) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_59 : Prepared 1 59 := Or.inr ⟨base1_59,init1_59⟩
def base1_60 : Nat := baseWord 1 60
theorem init1_60 : initialOK (boxAt 1 60) (cachedGrid 1 60) base1_60 = true ∧
    basicTree 1 60 base1_60 = true := by
  have h : (initialOK (boxAt 1 60) (cachedGrid 1 60) base1_60 &&
      basicTree 1 60 base1_60) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_60 : Prepared 1 60 := Or.inr ⟨base1_60,init1_60⟩
def base1_61 : Nat := baseWord 1 61
theorem init1_61 : initialOK (boxAt 1 61) (cachedGrid 1 61) base1_61 = true ∧
    basicTree 1 61 base1_61 = true := by
  have h : (initialOK (boxAt 1 61) (cachedGrid 1 61) base1_61 &&
      basicTree 1 61 base1_61) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_61 : Prepared 1 61 := Or.inr ⟨base1_61,init1_61⟩
def base1_62 : Nat := baseWord 1 62
theorem init1_62 : initialOK (boxAt 1 62) (cachedGrid 1 62) base1_62 = true ∧
    basicTree 1 62 base1_62 = true := by
  have h : (initialOK (boxAt 1 62) (cachedGrid 1 62) base1_62 &&
      basicTree 1 62 base1_62) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_62 : Prepared 1 62 := Or.inr ⟨base1_62,init1_62⟩
def base1_63 : Nat := baseWord 1 63
theorem init1_63 : initialOK (boxAt 1 63) (cachedGrid 1 63) base1_63 = true ∧
    basicTree 1 63 base1_63 = true := by
  have h : (initialOK (boxAt 1 63) (cachedGrid 1 63) base1_63 &&
      basicTree 1 63 base1_63) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_63 : Prepared 1 63 := Or.inr ⟨base1_63,init1_63⟩

end Stage8Universal.D512
