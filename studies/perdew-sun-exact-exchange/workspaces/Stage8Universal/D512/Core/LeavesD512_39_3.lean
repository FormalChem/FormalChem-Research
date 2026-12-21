import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base39_48 : Nat := baseWord 39 48
theorem init39_48 : initialOK (boxAt 39 48) (cachedGrid 39 48) base39_48 = true ∧
    basicTree 39 48 base39_48 = true := by
  have h : (initialOK (boxAt 39 48) (cachedGrid 39 48) base39_48 &&
      basicTree 39 48 base39_48) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_48 : Prepared 39 48 := Or.inr ⟨base39_48,init39_48⟩
def base39_49 : Nat := baseWord 39 49
theorem init39_49 : initialOK (boxAt 39 49) (cachedGrid 39 49) base39_49 = true ∧
    basicTree 39 49 base39_49 = true := by
  have h : (initialOK (boxAt 39 49) (cachedGrid 39 49) base39_49 &&
      basicTree 39 49 base39_49) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_49 : Prepared 39 49 := Or.inr ⟨base39_49,init39_49⟩
def base39_50 : Nat := baseWord 39 50
theorem init39_50 : initialOK (boxAt 39 50) (cachedGrid 39 50) base39_50 = true ∧
    basicTree 39 50 base39_50 = true := by
  have h : (initialOK (boxAt 39 50) (cachedGrid 39 50) base39_50 &&
      basicTree 39 50 base39_50) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_50 : Prepared 39 50 := Or.inr ⟨base39_50,init39_50⟩
def base39_51 : Nat := baseWord 39 51
theorem init39_51 : initialOK (boxAt 39 51) (cachedGrid 39 51) base39_51 = true ∧
    basicTree 39 51 base39_51 = true := by
  have h : (initialOK (boxAt 39 51) (cachedGrid 39 51) base39_51 &&
      basicTree 39 51 base39_51) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_51 : Prepared 39 51 := Or.inr ⟨base39_51,init39_51⟩
def base39_52 : Nat := baseWord 39 52
theorem init39_52 : initialOK (boxAt 39 52) (cachedGrid 39 52) base39_52 = true ∧
    basicTree 39 52 base39_52 = true := by
  have h : (initialOK (boxAt 39 52) (cachedGrid 39 52) base39_52 &&
      basicTree 39 52 base39_52) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_52 : Prepared 39 52 := Or.inr ⟨base39_52,init39_52⟩
def base39_53 : Nat := baseWord 39 53
theorem init39_53 : initialOK (boxAt 39 53) (cachedGrid 39 53) base39_53 = true ∧
    basicTree 39 53 base39_53 = true := by
  have h : (initialOK (boxAt 39 53) (cachedGrid 39 53) base39_53 &&
      basicTree 39 53 base39_53) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_53 : Prepared 39 53 := Or.inr ⟨base39_53,init39_53⟩
def base39_54 : Nat := baseWord 39 54
theorem init39_54 : initialOK (boxAt 39 54) (cachedGrid 39 54) base39_54 = true ∧
    basicTree 39 54 base39_54 = true := by
  have h : (initialOK (boxAt 39 54) (cachedGrid 39 54) base39_54 &&
      basicTree 39 54 base39_54) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_54 : Prepared 39 54 := Or.inr ⟨base39_54,init39_54⟩
def base39_55 : Nat := baseWord 39 55
theorem init39_55 : initialOK (boxAt 39 55) (cachedGrid 39 55) base39_55 = true ∧
    basicTree 39 55 base39_55 = true := by
  have h : (initialOK (boxAt 39 55) (cachedGrid 39 55) base39_55 &&
      basicTree 39 55 base39_55) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_55 : Prepared 39 55 := Or.inr ⟨base39_55,init39_55⟩
def base39_56 : Nat := baseWord 39 56
theorem init39_56 : initialOK (boxAt 39 56) (cachedGrid 39 56) base39_56 = true ∧
    basicTree 39 56 base39_56 = true := by
  have h : (initialOK (boxAt 39 56) (cachedGrid 39 56) base39_56 &&
      basicTree 39 56 base39_56) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_56 : Prepared 39 56 := Or.inr ⟨base39_56,init39_56⟩
def base39_57 : Nat := baseWord 39 57
theorem init39_57 : initialOK (boxAt 39 57) (cachedGrid 39 57) base39_57 = true ∧
    basicTree 39 57 base39_57 = true := by
  have h : (initialOK (boxAt 39 57) (cachedGrid 39 57) base39_57 &&
      basicTree 39 57 base39_57) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_57 : Prepared 39 57 := Or.inr ⟨base39_57,init39_57⟩
def base39_58 : Nat := baseWord 39 58
theorem init39_58 : initialOK (boxAt 39 58) (cachedGrid 39 58) base39_58 = true ∧
    basicTree 39 58 base39_58 = true := by
  have h : (initialOK (boxAt 39 58) (cachedGrid 39 58) base39_58 &&
      basicTree 39 58 base39_58) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_58 : Prepared 39 58 := Or.inr ⟨base39_58,init39_58⟩
def base39_59 : Nat := baseWord 39 59
theorem init39_59 : initialOK (boxAt 39 59) (cachedGrid 39 59) base39_59 = true ∧
    basicTree 39 59 base39_59 = true := by
  have h : (initialOK (boxAt 39 59) (cachedGrid 39 59) base39_59 &&
      basicTree 39 59 base39_59) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_59 : Prepared 39 59 := Or.inr ⟨base39_59,init39_59⟩
def base39_60 : Nat := baseWord 39 60
theorem init39_60 : initialOK (boxAt 39 60) (cachedGrid 39 60) base39_60 = true ∧
    basicTree 39 60 base39_60 = true := by
  have h : (initialOK (boxAt 39 60) (cachedGrid 39 60) base39_60 &&
      basicTree 39 60 base39_60) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_60 : Prepared 39 60 := Or.inr ⟨base39_60,init39_60⟩
def base39_61 : Nat := baseWord 39 61
theorem init39_61 : initialOK (boxAt 39 61) (cachedGrid 39 61) base39_61 = true ∧
    basicTree 39 61 base39_61 = true := by
  have h : (initialOK (boxAt 39 61) (cachedGrid 39 61) base39_61 &&
      basicTree 39 61 base39_61) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_61 : Prepared 39 61 := Or.inr ⟨base39_61,init39_61⟩
def base39_62 : Nat := baseWord 39 62
theorem init39_62 : initialOK (boxAt 39 62) (cachedGrid 39 62) base39_62 = true ∧
    basicTree 39 62 base39_62 = true := by
  have h : (initialOK (boxAt 39 62) (cachedGrid 39 62) base39_62 &&
      basicTree 39 62 base39_62) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_62 : Prepared 39 62 := Or.inr ⟨base39_62,init39_62⟩
def base39_63 : Nat := baseWord 39 63
theorem init39_63 : initialOK (boxAt 39 63) (cachedGrid 39 63) base39_63 = true ∧
    basicTree 39 63 base39_63 = true := by
  have h : (initialOK (boxAt 39 63) (cachedGrid 39 63) base39_63 &&
      basicTree 39 63 base39_63) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_63 : Prepared 39 63 := Or.inr ⟨base39_63,init39_63⟩

end Stage8Universal.D512
