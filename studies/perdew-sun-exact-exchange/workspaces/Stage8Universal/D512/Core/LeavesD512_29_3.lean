import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base29_48 : Nat := baseWord 29 48
theorem init29_48 : initialOK (boxAt 29 48) (cachedGrid 29 48) base29_48 = true ∧
    basicTree 29 48 base29_48 = true := by
  have h : (initialOK (boxAt 29 48) (cachedGrid 29 48) base29_48 &&
      basicTree 29 48 base29_48) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_48 : Prepared 29 48 := Or.inr ⟨base29_48,init29_48⟩
def base29_49 : Nat := baseWord 29 49
theorem init29_49 : initialOK (boxAt 29 49) (cachedGrid 29 49) base29_49 = true ∧
    basicTree 29 49 base29_49 = true := by
  have h : (initialOK (boxAt 29 49) (cachedGrid 29 49) base29_49 &&
      basicTree 29 49 base29_49) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_49 : Prepared 29 49 := Or.inr ⟨base29_49,init29_49⟩
def base29_50 : Nat := baseWord 29 50
theorem init29_50 : initialOK (boxAt 29 50) (cachedGrid 29 50) base29_50 = true ∧
    basicTree 29 50 base29_50 = true := by
  have h : (initialOK (boxAt 29 50) (cachedGrid 29 50) base29_50 &&
      basicTree 29 50 base29_50) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_50 : Prepared 29 50 := Or.inr ⟨base29_50,init29_50⟩
def base29_51 : Nat := baseWord 29 51
theorem init29_51 : initialOK (boxAt 29 51) (cachedGrid 29 51) base29_51 = true ∧
    basicTree 29 51 base29_51 = true := by
  have h : (initialOK (boxAt 29 51) (cachedGrid 29 51) base29_51 &&
      basicTree 29 51 base29_51) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_51 : Prepared 29 51 := Or.inr ⟨base29_51,init29_51⟩
def base29_52 : Nat := baseWord 29 52
theorem init29_52 : initialOK (boxAt 29 52) (cachedGrid 29 52) base29_52 = true ∧
    basicTree 29 52 base29_52 = true := by
  have h : (initialOK (boxAt 29 52) (cachedGrid 29 52) base29_52 &&
      basicTree 29 52 base29_52) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_52 : Prepared 29 52 := Or.inr ⟨base29_52,init29_52⟩
def base29_53 : Nat := baseWord 29 53
theorem init29_53 : initialOK (boxAt 29 53) (cachedGrid 29 53) base29_53 = true ∧
    basicTree 29 53 base29_53 = true := by
  have h : (initialOK (boxAt 29 53) (cachedGrid 29 53) base29_53 &&
      basicTree 29 53 base29_53) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_53 : Prepared 29 53 := Or.inr ⟨base29_53,init29_53⟩
def base29_54 : Nat := baseWord 29 54
theorem init29_54 : initialOK (boxAt 29 54) (cachedGrid 29 54) base29_54 = true ∧
    basicTree 29 54 base29_54 = true := by
  have h : (initialOK (boxAt 29 54) (cachedGrid 29 54) base29_54 &&
      basicTree 29 54 base29_54) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_54 : Prepared 29 54 := Or.inr ⟨base29_54,init29_54⟩
def base29_55 : Nat := baseWord 29 55
theorem init29_55 : initialOK (boxAt 29 55) (cachedGrid 29 55) base29_55 = true ∧
    basicTree 29 55 base29_55 = true := by
  have h : (initialOK (boxAt 29 55) (cachedGrid 29 55) base29_55 &&
      basicTree 29 55 base29_55) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_55 : Prepared 29 55 := Or.inr ⟨base29_55,init29_55⟩
def base29_56 : Nat := baseWord 29 56
theorem init29_56 : initialOK (boxAt 29 56) (cachedGrid 29 56) base29_56 = true ∧
    basicTree 29 56 base29_56 = true := by
  have h : (initialOK (boxAt 29 56) (cachedGrid 29 56) base29_56 &&
      basicTree 29 56 base29_56) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_56 : Prepared 29 56 := Or.inr ⟨base29_56,init29_56⟩
def base29_57 : Nat := baseWord 29 57
theorem init29_57 : initialOK (boxAt 29 57) (cachedGrid 29 57) base29_57 = true ∧
    basicTree 29 57 base29_57 = true := by
  have h : (initialOK (boxAt 29 57) (cachedGrid 29 57) base29_57 &&
      basicTree 29 57 base29_57) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_57 : Prepared 29 57 := Or.inr ⟨base29_57,init29_57⟩
def base29_58 : Nat := baseWord 29 58
theorem init29_58 : initialOK (boxAt 29 58) (cachedGrid 29 58) base29_58 = true ∧
    basicTree 29 58 base29_58 = true := by
  have h : (initialOK (boxAt 29 58) (cachedGrid 29 58) base29_58 &&
      basicTree 29 58 base29_58) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_58 : Prepared 29 58 := Or.inr ⟨base29_58,init29_58⟩
def base29_59 : Nat := baseWord 29 59
theorem init29_59 : initialOK (boxAt 29 59) (cachedGrid 29 59) base29_59 = true ∧
    basicTree 29 59 base29_59 = true := by
  have h : (initialOK (boxAt 29 59) (cachedGrid 29 59) base29_59 &&
      basicTree 29 59 base29_59) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_59 : Prepared 29 59 := Or.inr ⟨base29_59,init29_59⟩
def base29_60 : Nat := baseWord 29 60
theorem init29_60 : initialOK (boxAt 29 60) (cachedGrid 29 60) base29_60 = true ∧
    basicTree 29 60 base29_60 = true := by
  have h : (initialOK (boxAt 29 60) (cachedGrid 29 60) base29_60 &&
      basicTree 29 60 base29_60) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_60 : Prepared 29 60 := Or.inr ⟨base29_60,init29_60⟩
def base29_61 : Nat := baseWord 29 61
theorem init29_61 : initialOK (boxAt 29 61) (cachedGrid 29 61) base29_61 = true ∧
    basicTree 29 61 base29_61 = true := by
  have h : (initialOK (boxAt 29 61) (cachedGrid 29 61) base29_61 &&
      basicTree 29 61 base29_61) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_61 : Prepared 29 61 := Or.inr ⟨base29_61,init29_61⟩
def base29_62 : Nat := baseWord 29 62
theorem init29_62 : initialOK (boxAt 29 62) (cachedGrid 29 62) base29_62 = true ∧
    basicTree 29 62 base29_62 = true := by
  have h : (initialOK (boxAt 29 62) (cachedGrid 29 62) base29_62 &&
      basicTree 29 62 base29_62) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_62 : Prepared 29 62 := Or.inr ⟨base29_62,init29_62⟩
def base29_63 : Nat := baseWord 29 63
theorem init29_63 : initialOK (boxAt 29 63) (cachedGrid 29 63) base29_63 = true ∧
    basicTree 29 63 base29_63 = true := by
  have h : (initialOK (boxAt 29 63) (cachedGrid 29 63) base29_63 &&
      basicTree 29 63 base29_63) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_63 : Prepared 29 63 := Or.inr ⟨base29_63,init29_63⟩

end Stage8Universal.D512
