import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base59_48 : Nat := baseWord 59 48
theorem init59_48 : initialOK (boxAt 59 48) (cachedGrid 59 48) base59_48 = true ∧
    basicTree 59 48 base59_48 = true := by
  have h : (initialOK (boxAt 59 48) (cachedGrid 59 48) base59_48 &&
      basicTree 59 48 base59_48) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_48 : Prepared 59 48 := Or.inr ⟨base59_48,init59_48⟩
def base59_49 : Nat := baseWord 59 49
theorem init59_49 : initialOK (boxAt 59 49) (cachedGrid 59 49) base59_49 = true ∧
    basicTree 59 49 base59_49 = true := by
  have h : (initialOK (boxAt 59 49) (cachedGrid 59 49) base59_49 &&
      basicTree 59 49 base59_49) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_49 : Prepared 59 49 := Or.inr ⟨base59_49,init59_49⟩
def base59_50 : Nat := baseWord 59 50
theorem init59_50 : initialOK (boxAt 59 50) (cachedGrid 59 50) base59_50 = true ∧
    basicTree 59 50 base59_50 = true := by
  have h : (initialOK (boxAt 59 50) (cachedGrid 59 50) base59_50 &&
      basicTree 59 50 base59_50) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_50 : Prepared 59 50 := Or.inr ⟨base59_50,init59_50⟩
def base59_51 : Nat := baseWord 59 51
theorem init59_51 : initialOK (boxAt 59 51) (cachedGrid 59 51) base59_51 = true ∧
    basicTree 59 51 base59_51 = true := by
  have h : (initialOK (boxAt 59 51) (cachedGrid 59 51) base59_51 &&
      basicTree 59 51 base59_51) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_51 : Prepared 59 51 := Or.inr ⟨base59_51,init59_51⟩
def base59_52 : Nat := baseWord 59 52
theorem init59_52 : initialOK (boxAt 59 52) (cachedGrid 59 52) base59_52 = true ∧
    basicTree 59 52 base59_52 = true := by
  have h : (initialOK (boxAt 59 52) (cachedGrid 59 52) base59_52 &&
      basicTree 59 52 base59_52) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_52 : Prepared 59 52 := Or.inr ⟨base59_52,init59_52⟩
def base59_53 : Nat := baseWord 59 53
theorem init59_53 : initialOK (boxAt 59 53) (cachedGrid 59 53) base59_53 = true ∧
    basicTree 59 53 base59_53 = true := by
  have h : (initialOK (boxAt 59 53) (cachedGrid 59 53) base59_53 &&
      basicTree 59 53 base59_53) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_53 : Prepared 59 53 := Or.inr ⟨base59_53,init59_53⟩
def base59_54 : Nat := baseWord 59 54
theorem init59_54 : initialOK (boxAt 59 54) (cachedGrid 59 54) base59_54 = true ∧
    basicTree 59 54 base59_54 = true := by
  have h : (initialOK (boxAt 59 54) (cachedGrid 59 54) base59_54 &&
      basicTree 59 54 base59_54) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_54 : Prepared 59 54 := Or.inr ⟨base59_54,init59_54⟩
def base59_55 : Nat := baseWord 59 55
theorem init59_55 : initialOK (boxAt 59 55) (cachedGrid 59 55) base59_55 = true ∧
    basicTree 59 55 base59_55 = true := by
  have h : (initialOK (boxAt 59 55) (cachedGrid 59 55) base59_55 &&
      basicTree 59 55 base59_55) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_55 : Prepared 59 55 := Or.inr ⟨base59_55,init59_55⟩
def base59_56 : Nat := baseWord 59 56
theorem init59_56 : initialOK (boxAt 59 56) (cachedGrid 59 56) base59_56 = true ∧
    basicTree 59 56 base59_56 = true := by
  have h : (initialOK (boxAt 59 56) (cachedGrid 59 56) base59_56 &&
      basicTree 59 56 base59_56) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_56 : Prepared 59 56 := Or.inr ⟨base59_56,init59_56⟩
def base59_57 : Nat := baseWord 59 57
theorem init59_57 : initialOK (boxAt 59 57) (cachedGrid 59 57) base59_57 = true ∧
    basicTree 59 57 base59_57 = true := by
  have h : (initialOK (boxAt 59 57) (cachedGrid 59 57) base59_57 &&
      basicTree 59 57 base59_57) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_57 : Prepared 59 57 := Or.inr ⟨base59_57,init59_57⟩
def base59_58 : Nat := baseWord 59 58
theorem init59_58 : initialOK (boxAt 59 58) (cachedGrid 59 58) base59_58 = true ∧
    basicTree 59 58 base59_58 = true := by
  have h : (initialOK (boxAt 59 58) (cachedGrid 59 58) base59_58 &&
      basicTree 59 58 base59_58) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_58 : Prepared 59 58 := Or.inr ⟨base59_58,init59_58⟩
def base59_59 : Nat := baseWord 59 59
theorem init59_59 : initialOK (boxAt 59 59) (cachedGrid 59 59) base59_59 = true ∧
    basicTree 59 59 base59_59 = true := by
  have h : (initialOK (boxAt 59 59) (cachedGrid 59 59) base59_59 &&
      basicTree 59 59 base59_59) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_59 : Prepared 59 59 := Or.inr ⟨base59_59,init59_59⟩
def base59_60 : Nat := baseWord 59 60
theorem init59_60 : initialOK (boxAt 59 60) (cachedGrid 59 60) base59_60 = true ∧
    basicTree 59 60 base59_60 = true := by
  have h : (initialOK (boxAt 59 60) (cachedGrid 59 60) base59_60 &&
      basicTree 59 60 base59_60) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_60 : Prepared 59 60 := Or.inr ⟨base59_60,init59_60⟩
def base59_61 : Nat := baseWord 59 61
theorem init59_61 : initialOK (boxAt 59 61) (cachedGrid 59 61) base59_61 = true ∧
    basicTree 59 61 base59_61 = true := by
  have h : (initialOK (boxAt 59 61) (cachedGrid 59 61) base59_61 &&
      basicTree 59 61 base59_61) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_61 : Prepared 59 61 := Or.inr ⟨base59_61,init59_61⟩
def base59_62 : Nat := baseWord 59 62
theorem init59_62 : initialOK (boxAt 59 62) (cachedGrid 59 62) base59_62 = true ∧
    basicTree 59 62 base59_62 = true := by
  have h : (initialOK (boxAt 59 62) (cachedGrid 59 62) base59_62 &&
      basicTree 59 62 base59_62) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_62 : Prepared 59 62 := Or.inr ⟨base59_62,init59_62⟩
def base59_63 : Nat := baseWord 59 63
theorem init59_63 : initialOK (boxAt 59 63) (cachedGrid 59 63) base59_63 = true ∧
    basicTree 59 63 base59_63 = true := by
  have h : (initialOK (boxAt 59 63) (cachedGrid 59 63) base59_63 &&
      basicTree 59 63 base59_63) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_63 : Prepared 59 63 := Or.inr ⟨base59_63,init59_63⟩

end Stage8Universal.D512
