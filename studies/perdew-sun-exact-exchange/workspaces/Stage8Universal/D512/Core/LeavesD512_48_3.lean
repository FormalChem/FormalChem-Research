import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base48_48 : Nat := baseWord 48 48
theorem init48_48 : initialOK (boxAt 48 48) (cachedGrid 48 48) base48_48 = true ∧
    basicTree 48 48 base48_48 = true := by
  have h : (initialOK (boxAt 48 48) (cachedGrid 48 48) base48_48 &&
      basicTree 48 48 base48_48) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_48 : Prepared 48 48 := Or.inr ⟨base48_48,init48_48⟩
def base48_49 : Nat := baseWord 48 49
theorem init48_49 : initialOK (boxAt 48 49) (cachedGrid 48 49) base48_49 = true ∧
    basicTree 48 49 base48_49 = true := by
  have h : (initialOK (boxAt 48 49) (cachedGrid 48 49) base48_49 &&
      basicTree 48 49 base48_49) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_49 : Prepared 48 49 := Or.inr ⟨base48_49,init48_49⟩
def base48_50 : Nat := baseWord 48 50
theorem init48_50 : initialOK (boxAt 48 50) (cachedGrid 48 50) base48_50 = true ∧
    basicTree 48 50 base48_50 = true := by
  have h : (initialOK (boxAt 48 50) (cachedGrid 48 50) base48_50 &&
      basicTree 48 50 base48_50) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_50 : Prepared 48 50 := Or.inr ⟨base48_50,init48_50⟩
def base48_51 : Nat := baseWord 48 51
theorem init48_51 : initialOK (boxAt 48 51) (cachedGrid 48 51) base48_51 = true ∧
    basicTree 48 51 base48_51 = true := by
  have h : (initialOK (boxAt 48 51) (cachedGrid 48 51) base48_51 &&
      basicTree 48 51 base48_51) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_51 : Prepared 48 51 := Or.inr ⟨base48_51,init48_51⟩
def base48_52 : Nat := baseWord 48 52
theorem init48_52 : initialOK (boxAt 48 52) (cachedGrid 48 52) base48_52 = true ∧
    basicTree 48 52 base48_52 = true := by
  have h : (initialOK (boxAt 48 52) (cachedGrid 48 52) base48_52 &&
      basicTree 48 52 base48_52) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_52 : Prepared 48 52 := Or.inr ⟨base48_52,init48_52⟩
def base48_53 : Nat := baseWord 48 53
theorem init48_53 : initialOK (boxAt 48 53) (cachedGrid 48 53) base48_53 = true ∧
    basicTree 48 53 base48_53 = true := by
  have h : (initialOK (boxAt 48 53) (cachedGrid 48 53) base48_53 &&
      basicTree 48 53 base48_53) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_53 : Prepared 48 53 := Or.inr ⟨base48_53,init48_53⟩
def base48_54 : Nat := baseWord 48 54
theorem init48_54 : initialOK (boxAt 48 54) (cachedGrid 48 54) base48_54 = true ∧
    basicTree 48 54 base48_54 = true := by
  have h : (initialOK (boxAt 48 54) (cachedGrid 48 54) base48_54 &&
      basicTree 48 54 base48_54) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_54 : Prepared 48 54 := Or.inr ⟨base48_54,init48_54⟩
def base48_55 : Nat := baseWord 48 55
theorem init48_55 : initialOK (boxAt 48 55) (cachedGrid 48 55) base48_55 = true ∧
    basicTree 48 55 base48_55 = true := by
  have h : (initialOK (boxAt 48 55) (cachedGrid 48 55) base48_55 &&
      basicTree 48 55 base48_55) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_55 : Prepared 48 55 := Or.inr ⟨base48_55,init48_55⟩
def base48_56 : Nat := baseWord 48 56
theorem init48_56 : initialOK (boxAt 48 56) (cachedGrid 48 56) base48_56 = true ∧
    basicTree 48 56 base48_56 = true := by
  have h : (initialOK (boxAt 48 56) (cachedGrid 48 56) base48_56 &&
      basicTree 48 56 base48_56) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_56 : Prepared 48 56 := Or.inr ⟨base48_56,init48_56⟩
def base48_57 : Nat := baseWord 48 57
theorem init48_57 : initialOK (boxAt 48 57) (cachedGrid 48 57) base48_57 = true ∧
    basicTree 48 57 base48_57 = true := by
  have h : (initialOK (boxAt 48 57) (cachedGrid 48 57) base48_57 &&
      basicTree 48 57 base48_57) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_57 : Prepared 48 57 := Or.inr ⟨base48_57,init48_57⟩
def base48_58 : Nat := baseWord 48 58
theorem init48_58 : initialOK (boxAt 48 58) (cachedGrid 48 58) base48_58 = true ∧
    basicTree 48 58 base48_58 = true := by
  have h : (initialOK (boxAt 48 58) (cachedGrid 48 58) base48_58 &&
      basicTree 48 58 base48_58) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_58 : Prepared 48 58 := Or.inr ⟨base48_58,init48_58⟩
def base48_59 : Nat := baseWord 48 59
theorem init48_59 : initialOK (boxAt 48 59) (cachedGrid 48 59) base48_59 = true ∧
    basicTree 48 59 base48_59 = true := by
  have h : (initialOK (boxAt 48 59) (cachedGrid 48 59) base48_59 &&
      basicTree 48 59 base48_59) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_59 : Prepared 48 59 := Or.inr ⟨base48_59,init48_59⟩
def base48_60 : Nat := baseWord 48 60
theorem init48_60 : initialOK (boxAt 48 60) (cachedGrid 48 60) base48_60 = true ∧
    basicTree 48 60 base48_60 = true := by
  have h : (initialOK (boxAt 48 60) (cachedGrid 48 60) base48_60 &&
      basicTree 48 60 base48_60) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_60 : Prepared 48 60 := Or.inr ⟨base48_60,init48_60⟩
def base48_61 : Nat := baseWord 48 61
theorem init48_61 : initialOK (boxAt 48 61) (cachedGrid 48 61) base48_61 = true ∧
    basicTree 48 61 base48_61 = true := by
  have h : (initialOK (boxAt 48 61) (cachedGrid 48 61) base48_61 &&
      basicTree 48 61 base48_61) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_61 : Prepared 48 61 := Or.inr ⟨base48_61,init48_61⟩
def base48_62 : Nat := baseWord 48 62
theorem init48_62 : initialOK (boxAt 48 62) (cachedGrid 48 62) base48_62 = true ∧
    basicTree 48 62 base48_62 = true := by
  have h : (initialOK (boxAt 48 62) (cachedGrid 48 62) base48_62 &&
      basicTree 48 62 base48_62) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_62 : Prepared 48 62 := Or.inr ⟨base48_62,init48_62⟩
def base48_63 : Nat := baseWord 48 63
theorem init48_63 : initialOK (boxAt 48 63) (cachedGrid 48 63) base48_63 = true ∧
    basicTree 48 63 base48_63 = true := by
  have h : (initialOK (boxAt 48 63) (cachedGrid 48 63) base48_63 &&
      basicTree 48 63 base48_63) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_63 : Prepared 48 63 := Or.inr ⟨base48_63,init48_63⟩

end Stage8Universal.D512
