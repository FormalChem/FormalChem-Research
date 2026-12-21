import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base38_48 : Nat := baseWord 38 48
theorem init38_48 : initialOK (boxAt 38 48) (cachedGrid 38 48) base38_48 = true ∧
    basicTree 38 48 base38_48 = true := by
  have h : (initialOK (boxAt 38 48) (cachedGrid 38 48) base38_48 &&
      basicTree 38 48 base38_48) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_48 : Prepared 38 48 := Or.inr ⟨base38_48,init38_48⟩
def base38_49 : Nat := baseWord 38 49
theorem init38_49 : initialOK (boxAt 38 49) (cachedGrid 38 49) base38_49 = true ∧
    basicTree 38 49 base38_49 = true := by
  have h : (initialOK (boxAt 38 49) (cachedGrid 38 49) base38_49 &&
      basicTree 38 49 base38_49) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_49 : Prepared 38 49 := Or.inr ⟨base38_49,init38_49⟩
def base38_50 : Nat := baseWord 38 50
theorem init38_50 : initialOK (boxAt 38 50) (cachedGrid 38 50) base38_50 = true ∧
    basicTree 38 50 base38_50 = true := by
  have h : (initialOK (boxAt 38 50) (cachedGrid 38 50) base38_50 &&
      basicTree 38 50 base38_50) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_50 : Prepared 38 50 := Or.inr ⟨base38_50,init38_50⟩
def base38_51 : Nat := baseWord 38 51
theorem init38_51 : initialOK (boxAt 38 51) (cachedGrid 38 51) base38_51 = true ∧
    basicTree 38 51 base38_51 = true := by
  have h : (initialOK (boxAt 38 51) (cachedGrid 38 51) base38_51 &&
      basicTree 38 51 base38_51) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_51 : Prepared 38 51 := Or.inr ⟨base38_51,init38_51⟩
def base38_52 : Nat := baseWord 38 52
theorem init38_52 : initialOK (boxAt 38 52) (cachedGrid 38 52) base38_52 = true ∧
    basicTree 38 52 base38_52 = true := by
  have h : (initialOK (boxAt 38 52) (cachedGrid 38 52) base38_52 &&
      basicTree 38 52 base38_52) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_52 : Prepared 38 52 := Or.inr ⟨base38_52,init38_52⟩
def base38_53 : Nat := baseWord 38 53
theorem init38_53 : initialOK (boxAt 38 53) (cachedGrid 38 53) base38_53 = true ∧
    basicTree 38 53 base38_53 = true := by
  have h : (initialOK (boxAt 38 53) (cachedGrid 38 53) base38_53 &&
      basicTree 38 53 base38_53) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_53 : Prepared 38 53 := Or.inr ⟨base38_53,init38_53⟩
def base38_54 : Nat := baseWord 38 54
theorem init38_54 : initialOK (boxAt 38 54) (cachedGrid 38 54) base38_54 = true ∧
    basicTree 38 54 base38_54 = true := by
  have h : (initialOK (boxAt 38 54) (cachedGrid 38 54) base38_54 &&
      basicTree 38 54 base38_54) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_54 : Prepared 38 54 := Or.inr ⟨base38_54,init38_54⟩
def base38_55 : Nat := baseWord 38 55
theorem init38_55 : initialOK (boxAt 38 55) (cachedGrid 38 55) base38_55 = true ∧
    basicTree 38 55 base38_55 = true := by
  have h : (initialOK (boxAt 38 55) (cachedGrid 38 55) base38_55 &&
      basicTree 38 55 base38_55) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_55 : Prepared 38 55 := Or.inr ⟨base38_55,init38_55⟩
def base38_56 : Nat := baseWord 38 56
theorem init38_56 : initialOK (boxAt 38 56) (cachedGrid 38 56) base38_56 = true ∧
    basicTree 38 56 base38_56 = true := by
  have h : (initialOK (boxAt 38 56) (cachedGrid 38 56) base38_56 &&
      basicTree 38 56 base38_56) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_56 : Prepared 38 56 := Or.inr ⟨base38_56,init38_56⟩
def base38_57 : Nat := baseWord 38 57
theorem init38_57 : initialOK (boxAt 38 57) (cachedGrid 38 57) base38_57 = true ∧
    basicTree 38 57 base38_57 = true := by
  have h : (initialOK (boxAt 38 57) (cachedGrid 38 57) base38_57 &&
      basicTree 38 57 base38_57) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_57 : Prepared 38 57 := Or.inr ⟨base38_57,init38_57⟩
def base38_58 : Nat := baseWord 38 58
theorem init38_58 : initialOK (boxAt 38 58) (cachedGrid 38 58) base38_58 = true ∧
    basicTree 38 58 base38_58 = true := by
  have h : (initialOK (boxAt 38 58) (cachedGrid 38 58) base38_58 &&
      basicTree 38 58 base38_58) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_58 : Prepared 38 58 := Or.inr ⟨base38_58,init38_58⟩
def base38_59 : Nat := baseWord 38 59
theorem init38_59 : initialOK (boxAt 38 59) (cachedGrid 38 59) base38_59 = true ∧
    basicTree 38 59 base38_59 = true := by
  have h : (initialOK (boxAt 38 59) (cachedGrid 38 59) base38_59 &&
      basicTree 38 59 base38_59) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_59 : Prepared 38 59 := Or.inr ⟨base38_59,init38_59⟩
def base38_60 : Nat := baseWord 38 60
theorem init38_60 : initialOK (boxAt 38 60) (cachedGrid 38 60) base38_60 = true ∧
    basicTree 38 60 base38_60 = true := by
  have h : (initialOK (boxAt 38 60) (cachedGrid 38 60) base38_60 &&
      basicTree 38 60 base38_60) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_60 : Prepared 38 60 := Or.inr ⟨base38_60,init38_60⟩
def base38_61 : Nat := baseWord 38 61
theorem init38_61 : initialOK (boxAt 38 61) (cachedGrid 38 61) base38_61 = true ∧
    basicTree 38 61 base38_61 = true := by
  have h : (initialOK (boxAt 38 61) (cachedGrid 38 61) base38_61 &&
      basicTree 38 61 base38_61) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_61 : Prepared 38 61 := Or.inr ⟨base38_61,init38_61⟩
def base38_62 : Nat := baseWord 38 62
theorem init38_62 : initialOK (boxAt 38 62) (cachedGrid 38 62) base38_62 = true ∧
    basicTree 38 62 base38_62 = true := by
  have h : (initialOK (boxAt 38 62) (cachedGrid 38 62) base38_62 &&
      basicTree 38 62 base38_62) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_62 : Prepared 38 62 := Or.inr ⟨base38_62,init38_62⟩
def base38_63 : Nat := baseWord 38 63
theorem init38_63 : initialOK (boxAt 38 63) (cachedGrid 38 63) base38_63 = true ∧
    basicTree 38 63 base38_63 = true := by
  have h : (initialOK (boxAt 38 63) (cachedGrid 38 63) base38_63 &&
      basicTree 38 63 base38_63) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_63 : Prepared 38 63 := Or.inr ⟨base38_63,init38_63⟩

end Stage8Universal.D512
