import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base24_48 : Nat := baseWord 24 48
theorem init24_48 : initialOK (boxAt 24 48) (cachedGrid 24 48) base24_48 = true ∧
    basicTree 24 48 base24_48 = true := by
  have h : (initialOK (boxAt 24 48) (cachedGrid 24 48) base24_48 &&
      basicTree 24 48 base24_48) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_48 : Prepared 24 48 := Or.inr ⟨base24_48,init24_48⟩
def base24_49 : Nat := baseWord 24 49
theorem init24_49 : initialOK (boxAt 24 49) (cachedGrid 24 49) base24_49 = true ∧
    basicTree 24 49 base24_49 = true := by
  have h : (initialOK (boxAt 24 49) (cachedGrid 24 49) base24_49 &&
      basicTree 24 49 base24_49) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_49 : Prepared 24 49 := Or.inr ⟨base24_49,init24_49⟩
def base24_50 : Nat := baseWord 24 50
theorem init24_50 : initialOK (boxAt 24 50) (cachedGrid 24 50) base24_50 = true ∧
    basicTree 24 50 base24_50 = true := by
  have h : (initialOK (boxAt 24 50) (cachedGrid 24 50) base24_50 &&
      basicTree 24 50 base24_50) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_50 : Prepared 24 50 := Or.inr ⟨base24_50,init24_50⟩
def base24_51 : Nat := baseWord 24 51
theorem init24_51 : initialOK (boxAt 24 51) (cachedGrid 24 51) base24_51 = true ∧
    basicTree 24 51 base24_51 = true := by
  have h : (initialOK (boxAt 24 51) (cachedGrid 24 51) base24_51 &&
      basicTree 24 51 base24_51) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_51 : Prepared 24 51 := Or.inr ⟨base24_51,init24_51⟩
def base24_52 : Nat := baseWord 24 52
theorem init24_52 : initialOK (boxAt 24 52) (cachedGrid 24 52) base24_52 = true ∧
    basicTree 24 52 base24_52 = true := by
  have h : (initialOK (boxAt 24 52) (cachedGrid 24 52) base24_52 &&
      basicTree 24 52 base24_52) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_52 : Prepared 24 52 := Or.inr ⟨base24_52,init24_52⟩
def base24_53 : Nat := baseWord 24 53
theorem init24_53 : initialOK (boxAt 24 53) (cachedGrid 24 53) base24_53 = true ∧
    basicTree 24 53 base24_53 = true := by
  have h : (initialOK (boxAt 24 53) (cachedGrid 24 53) base24_53 &&
      basicTree 24 53 base24_53) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_53 : Prepared 24 53 := Or.inr ⟨base24_53,init24_53⟩
def base24_54 : Nat := baseWord 24 54
theorem init24_54 : initialOK (boxAt 24 54) (cachedGrid 24 54) base24_54 = true ∧
    basicTree 24 54 base24_54 = true := by
  have h : (initialOK (boxAt 24 54) (cachedGrid 24 54) base24_54 &&
      basicTree 24 54 base24_54) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_54 : Prepared 24 54 := Or.inr ⟨base24_54,init24_54⟩
def base24_55 : Nat := baseWord 24 55
theorem init24_55 : initialOK (boxAt 24 55) (cachedGrid 24 55) base24_55 = true ∧
    basicTree 24 55 base24_55 = true := by
  have h : (initialOK (boxAt 24 55) (cachedGrid 24 55) base24_55 &&
      basicTree 24 55 base24_55) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_55 : Prepared 24 55 := Or.inr ⟨base24_55,init24_55⟩
def base24_56 : Nat := baseWord 24 56
theorem init24_56 : initialOK (boxAt 24 56) (cachedGrid 24 56) base24_56 = true ∧
    basicTree 24 56 base24_56 = true := by
  have h : (initialOK (boxAt 24 56) (cachedGrid 24 56) base24_56 &&
      basicTree 24 56 base24_56) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_56 : Prepared 24 56 := Or.inr ⟨base24_56,init24_56⟩
def base24_57 : Nat := baseWord 24 57
theorem init24_57 : initialOK (boxAt 24 57) (cachedGrid 24 57) base24_57 = true ∧
    basicTree 24 57 base24_57 = true := by
  have h : (initialOK (boxAt 24 57) (cachedGrid 24 57) base24_57 &&
      basicTree 24 57 base24_57) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_57 : Prepared 24 57 := Or.inr ⟨base24_57,init24_57⟩
def base24_58 : Nat := baseWord 24 58
theorem init24_58 : initialOK (boxAt 24 58) (cachedGrid 24 58) base24_58 = true ∧
    basicTree 24 58 base24_58 = true := by
  have h : (initialOK (boxAt 24 58) (cachedGrid 24 58) base24_58 &&
      basicTree 24 58 base24_58) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_58 : Prepared 24 58 := Or.inr ⟨base24_58,init24_58⟩
def base24_59 : Nat := baseWord 24 59
theorem init24_59 : initialOK (boxAt 24 59) (cachedGrid 24 59) base24_59 = true ∧
    basicTree 24 59 base24_59 = true := by
  have h : (initialOK (boxAt 24 59) (cachedGrid 24 59) base24_59 &&
      basicTree 24 59 base24_59) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_59 : Prepared 24 59 := Or.inr ⟨base24_59,init24_59⟩
def base24_60 : Nat := baseWord 24 60
theorem init24_60 : initialOK (boxAt 24 60) (cachedGrid 24 60) base24_60 = true ∧
    basicTree 24 60 base24_60 = true := by
  have h : (initialOK (boxAt 24 60) (cachedGrid 24 60) base24_60 &&
      basicTree 24 60 base24_60) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_60 : Prepared 24 60 := Or.inr ⟨base24_60,init24_60⟩
def base24_61 : Nat := baseWord 24 61
theorem init24_61 : initialOK (boxAt 24 61) (cachedGrid 24 61) base24_61 = true ∧
    basicTree 24 61 base24_61 = true := by
  have h : (initialOK (boxAt 24 61) (cachedGrid 24 61) base24_61 &&
      basicTree 24 61 base24_61) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_61 : Prepared 24 61 := Or.inr ⟨base24_61,init24_61⟩
def base24_62 : Nat := baseWord 24 62
theorem init24_62 : initialOK (boxAt 24 62) (cachedGrid 24 62) base24_62 = true ∧
    basicTree 24 62 base24_62 = true := by
  have h : (initialOK (boxAt 24 62) (cachedGrid 24 62) base24_62 &&
      basicTree 24 62 base24_62) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_62 : Prepared 24 62 := Or.inr ⟨base24_62,init24_62⟩
def base24_63 : Nat := baseWord 24 63
theorem init24_63 : initialOK (boxAt 24 63) (cachedGrid 24 63) base24_63 = true ∧
    basicTree 24 63 base24_63 = true := by
  have h : (initialOK (boxAt 24 63) (cachedGrid 24 63) base24_63 &&
      basicTree 24 63 base24_63) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_63 : Prepared 24 63 := Or.inr ⟨base24_63,init24_63⟩

end Stage8Universal.D512
