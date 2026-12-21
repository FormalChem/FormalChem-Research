import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base27_48 : Nat := baseWord 27 48
theorem init27_48 : initialOK (boxAt 27 48) (cachedGrid 27 48) base27_48 = true ∧
    basicTree 27 48 base27_48 = true := by
  have h : (initialOK (boxAt 27 48) (cachedGrid 27 48) base27_48 &&
      basicTree 27 48 base27_48) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_48 : Prepared 27 48 := Or.inr ⟨base27_48,init27_48⟩
def base27_49 : Nat := baseWord 27 49
theorem init27_49 : initialOK (boxAt 27 49) (cachedGrid 27 49) base27_49 = true ∧
    basicTree 27 49 base27_49 = true := by
  have h : (initialOK (boxAt 27 49) (cachedGrid 27 49) base27_49 &&
      basicTree 27 49 base27_49) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_49 : Prepared 27 49 := Or.inr ⟨base27_49,init27_49⟩
def base27_50 : Nat := baseWord 27 50
theorem init27_50 : initialOK (boxAt 27 50) (cachedGrid 27 50) base27_50 = true ∧
    basicTree 27 50 base27_50 = true := by
  have h : (initialOK (boxAt 27 50) (cachedGrid 27 50) base27_50 &&
      basicTree 27 50 base27_50) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_50 : Prepared 27 50 := Or.inr ⟨base27_50,init27_50⟩
def base27_51 : Nat := baseWord 27 51
theorem init27_51 : initialOK (boxAt 27 51) (cachedGrid 27 51) base27_51 = true ∧
    basicTree 27 51 base27_51 = true := by
  have h : (initialOK (boxAt 27 51) (cachedGrid 27 51) base27_51 &&
      basicTree 27 51 base27_51) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_51 : Prepared 27 51 := Or.inr ⟨base27_51,init27_51⟩
def base27_52 : Nat := baseWord 27 52
theorem init27_52 : initialOK (boxAt 27 52) (cachedGrid 27 52) base27_52 = true ∧
    basicTree 27 52 base27_52 = true := by
  have h : (initialOK (boxAt 27 52) (cachedGrid 27 52) base27_52 &&
      basicTree 27 52 base27_52) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_52 : Prepared 27 52 := Or.inr ⟨base27_52,init27_52⟩
def base27_53 : Nat := baseWord 27 53
theorem init27_53 : initialOK (boxAt 27 53) (cachedGrid 27 53) base27_53 = true ∧
    basicTree 27 53 base27_53 = true := by
  have h : (initialOK (boxAt 27 53) (cachedGrid 27 53) base27_53 &&
      basicTree 27 53 base27_53) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_53 : Prepared 27 53 := Or.inr ⟨base27_53,init27_53⟩
def base27_54 : Nat := baseWord 27 54
theorem init27_54 : initialOK (boxAt 27 54) (cachedGrid 27 54) base27_54 = true ∧
    basicTree 27 54 base27_54 = true := by
  have h : (initialOK (boxAt 27 54) (cachedGrid 27 54) base27_54 &&
      basicTree 27 54 base27_54) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_54 : Prepared 27 54 := Or.inr ⟨base27_54,init27_54⟩
def base27_55 : Nat := baseWord 27 55
theorem init27_55 : initialOK (boxAt 27 55) (cachedGrid 27 55) base27_55 = true ∧
    basicTree 27 55 base27_55 = true := by
  have h : (initialOK (boxAt 27 55) (cachedGrid 27 55) base27_55 &&
      basicTree 27 55 base27_55) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_55 : Prepared 27 55 := Or.inr ⟨base27_55,init27_55⟩
def base27_56 : Nat := baseWord 27 56
theorem init27_56 : initialOK (boxAt 27 56) (cachedGrid 27 56) base27_56 = true ∧
    basicTree 27 56 base27_56 = true := by
  have h : (initialOK (boxAt 27 56) (cachedGrid 27 56) base27_56 &&
      basicTree 27 56 base27_56) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_56 : Prepared 27 56 := Or.inr ⟨base27_56,init27_56⟩
def base27_57 : Nat := baseWord 27 57
theorem init27_57 : initialOK (boxAt 27 57) (cachedGrid 27 57) base27_57 = true ∧
    basicTree 27 57 base27_57 = true := by
  have h : (initialOK (boxAt 27 57) (cachedGrid 27 57) base27_57 &&
      basicTree 27 57 base27_57) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_57 : Prepared 27 57 := Or.inr ⟨base27_57,init27_57⟩
def base27_58 : Nat := baseWord 27 58
theorem init27_58 : initialOK (boxAt 27 58) (cachedGrid 27 58) base27_58 = true ∧
    basicTree 27 58 base27_58 = true := by
  have h : (initialOK (boxAt 27 58) (cachedGrid 27 58) base27_58 &&
      basicTree 27 58 base27_58) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_58 : Prepared 27 58 := Or.inr ⟨base27_58,init27_58⟩
def base27_59 : Nat := baseWord 27 59
theorem init27_59 : initialOK (boxAt 27 59) (cachedGrid 27 59) base27_59 = true ∧
    basicTree 27 59 base27_59 = true := by
  have h : (initialOK (boxAt 27 59) (cachedGrid 27 59) base27_59 &&
      basicTree 27 59 base27_59) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_59 : Prepared 27 59 := Or.inr ⟨base27_59,init27_59⟩
def base27_60 : Nat := baseWord 27 60
theorem init27_60 : initialOK (boxAt 27 60) (cachedGrid 27 60) base27_60 = true ∧
    basicTree 27 60 base27_60 = true := by
  have h : (initialOK (boxAt 27 60) (cachedGrid 27 60) base27_60 &&
      basicTree 27 60 base27_60) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_60 : Prepared 27 60 := Or.inr ⟨base27_60,init27_60⟩
def base27_61 : Nat := baseWord 27 61
theorem init27_61 : initialOK (boxAt 27 61) (cachedGrid 27 61) base27_61 = true ∧
    basicTree 27 61 base27_61 = true := by
  have h : (initialOK (boxAt 27 61) (cachedGrid 27 61) base27_61 &&
      basicTree 27 61 base27_61) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_61 : Prepared 27 61 := Or.inr ⟨base27_61,init27_61⟩
def base27_62 : Nat := baseWord 27 62
theorem init27_62 : initialOK (boxAt 27 62) (cachedGrid 27 62) base27_62 = true ∧
    basicTree 27 62 base27_62 = true := by
  have h : (initialOK (boxAt 27 62) (cachedGrid 27 62) base27_62 &&
      basicTree 27 62 base27_62) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_62 : Prepared 27 62 := Or.inr ⟨base27_62,init27_62⟩
def base27_63 : Nat := baseWord 27 63
theorem init27_63 : initialOK (boxAt 27 63) (cachedGrid 27 63) base27_63 = true ∧
    basicTree 27 63 base27_63 = true := by
  have h : (initialOK (boxAt 27 63) (cachedGrid 27 63) base27_63 &&
      basicTree 27 63 base27_63) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_63 : Prepared 27 63 := Or.inr ⟨base27_63,init27_63⟩

end Stage8Universal.D512
