import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base20_48 : Nat := baseWord 20 48
theorem init20_48 : initialOK (boxAt 20 48) (cachedGrid 20 48) base20_48 = true ∧
    basicTree 20 48 base20_48 = true := by
  have h : (initialOK (boxAt 20 48) (cachedGrid 20 48) base20_48 &&
      basicTree 20 48 base20_48) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_48 : Prepared 20 48 := Or.inr ⟨base20_48,init20_48⟩
def base20_49 : Nat := baseWord 20 49
theorem init20_49 : initialOK (boxAt 20 49) (cachedGrid 20 49) base20_49 = true ∧
    basicTree 20 49 base20_49 = true := by
  have h : (initialOK (boxAt 20 49) (cachedGrid 20 49) base20_49 &&
      basicTree 20 49 base20_49) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_49 : Prepared 20 49 := Or.inr ⟨base20_49,init20_49⟩
def base20_50 : Nat := baseWord 20 50
theorem init20_50 : initialOK (boxAt 20 50) (cachedGrid 20 50) base20_50 = true ∧
    basicTree 20 50 base20_50 = true := by
  have h : (initialOK (boxAt 20 50) (cachedGrid 20 50) base20_50 &&
      basicTree 20 50 base20_50) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_50 : Prepared 20 50 := Or.inr ⟨base20_50,init20_50⟩
def base20_51 : Nat := baseWord 20 51
theorem init20_51 : initialOK (boxAt 20 51) (cachedGrid 20 51) base20_51 = true ∧
    basicTree 20 51 base20_51 = true := by
  have h : (initialOK (boxAt 20 51) (cachedGrid 20 51) base20_51 &&
      basicTree 20 51 base20_51) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_51 : Prepared 20 51 := Or.inr ⟨base20_51,init20_51⟩
def base20_52 : Nat := baseWord 20 52
theorem init20_52 : initialOK (boxAt 20 52) (cachedGrid 20 52) base20_52 = true ∧
    basicTree 20 52 base20_52 = true := by
  have h : (initialOK (boxAt 20 52) (cachedGrid 20 52) base20_52 &&
      basicTree 20 52 base20_52) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_52 : Prepared 20 52 := Or.inr ⟨base20_52,init20_52⟩
def base20_53 : Nat := baseWord 20 53
theorem init20_53 : initialOK (boxAt 20 53) (cachedGrid 20 53) base20_53 = true ∧
    basicTree 20 53 base20_53 = true := by
  have h : (initialOK (boxAt 20 53) (cachedGrid 20 53) base20_53 &&
      basicTree 20 53 base20_53) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_53 : Prepared 20 53 := Or.inr ⟨base20_53,init20_53⟩
def base20_54 : Nat := baseWord 20 54
theorem init20_54 : initialOK (boxAt 20 54) (cachedGrid 20 54) base20_54 = true ∧
    basicTree 20 54 base20_54 = true := by
  have h : (initialOK (boxAt 20 54) (cachedGrid 20 54) base20_54 &&
      basicTree 20 54 base20_54) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_54 : Prepared 20 54 := Or.inr ⟨base20_54,init20_54⟩
def base20_55 : Nat := baseWord 20 55
theorem init20_55 : initialOK (boxAt 20 55) (cachedGrid 20 55) base20_55 = true ∧
    basicTree 20 55 base20_55 = true := by
  have h : (initialOK (boxAt 20 55) (cachedGrid 20 55) base20_55 &&
      basicTree 20 55 base20_55) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_55 : Prepared 20 55 := Or.inr ⟨base20_55,init20_55⟩
def base20_56 : Nat := baseWord 20 56
theorem init20_56 : initialOK (boxAt 20 56) (cachedGrid 20 56) base20_56 = true ∧
    basicTree 20 56 base20_56 = true := by
  have h : (initialOK (boxAt 20 56) (cachedGrid 20 56) base20_56 &&
      basicTree 20 56 base20_56) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_56 : Prepared 20 56 := Or.inr ⟨base20_56,init20_56⟩
def base20_57 : Nat := baseWord 20 57
theorem init20_57 : initialOK (boxAt 20 57) (cachedGrid 20 57) base20_57 = true ∧
    basicTree 20 57 base20_57 = true := by
  have h : (initialOK (boxAt 20 57) (cachedGrid 20 57) base20_57 &&
      basicTree 20 57 base20_57) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_57 : Prepared 20 57 := Or.inr ⟨base20_57,init20_57⟩
def base20_58 : Nat := baseWord 20 58
theorem init20_58 : initialOK (boxAt 20 58) (cachedGrid 20 58) base20_58 = true ∧
    basicTree 20 58 base20_58 = true := by
  have h : (initialOK (boxAt 20 58) (cachedGrid 20 58) base20_58 &&
      basicTree 20 58 base20_58) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_58 : Prepared 20 58 := Or.inr ⟨base20_58,init20_58⟩
def base20_59 : Nat := baseWord 20 59
theorem init20_59 : initialOK (boxAt 20 59) (cachedGrid 20 59) base20_59 = true ∧
    basicTree 20 59 base20_59 = true := by
  have h : (initialOK (boxAt 20 59) (cachedGrid 20 59) base20_59 &&
      basicTree 20 59 base20_59) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_59 : Prepared 20 59 := Or.inr ⟨base20_59,init20_59⟩
def base20_60 : Nat := baseWord 20 60
theorem init20_60 : initialOK (boxAt 20 60) (cachedGrid 20 60) base20_60 = true ∧
    basicTree 20 60 base20_60 = true := by
  have h : (initialOK (boxAt 20 60) (cachedGrid 20 60) base20_60 &&
      basicTree 20 60 base20_60) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_60 : Prepared 20 60 := Or.inr ⟨base20_60,init20_60⟩
def base20_61 : Nat := baseWord 20 61
theorem init20_61 : initialOK (boxAt 20 61) (cachedGrid 20 61) base20_61 = true ∧
    basicTree 20 61 base20_61 = true := by
  have h : (initialOK (boxAt 20 61) (cachedGrid 20 61) base20_61 &&
      basicTree 20 61 base20_61) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_61 : Prepared 20 61 := Or.inr ⟨base20_61,init20_61⟩
def base20_62 : Nat := baseWord 20 62
theorem init20_62 : initialOK (boxAt 20 62) (cachedGrid 20 62) base20_62 = true ∧
    basicTree 20 62 base20_62 = true := by
  have h : (initialOK (boxAt 20 62) (cachedGrid 20 62) base20_62 &&
      basicTree 20 62 base20_62) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_62 : Prepared 20 62 := Or.inr ⟨base20_62,init20_62⟩
def base20_63 : Nat := baseWord 20 63
theorem init20_63 : initialOK (boxAt 20 63) (cachedGrid 20 63) base20_63 = true ∧
    basicTree 20 63 base20_63 = true := by
  have h : (initialOK (boxAt 20 63) (cachedGrid 20 63) base20_63 &&
      basicTree 20 63 base20_63) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_63 : Prepared 20 63 := Or.inr ⟨base20_63,init20_63⟩

end Stage8Universal.D512
