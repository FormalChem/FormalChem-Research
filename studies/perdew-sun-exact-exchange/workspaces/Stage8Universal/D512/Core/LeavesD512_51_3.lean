import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base51_48 : Nat := baseWord 51 48
theorem init51_48 : initialOK (boxAt 51 48) (cachedGrid 51 48) base51_48 = true ∧
    basicTree 51 48 base51_48 = true := by
  have h : (initialOK (boxAt 51 48) (cachedGrid 51 48) base51_48 &&
      basicTree 51 48 base51_48) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_48 : Prepared 51 48 := Or.inr ⟨base51_48,init51_48⟩
def base51_49 : Nat := baseWord 51 49
theorem init51_49 : initialOK (boxAt 51 49) (cachedGrid 51 49) base51_49 = true ∧
    basicTree 51 49 base51_49 = true := by
  have h : (initialOK (boxAt 51 49) (cachedGrid 51 49) base51_49 &&
      basicTree 51 49 base51_49) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_49 : Prepared 51 49 := Or.inr ⟨base51_49,init51_49⟩
def base51_50 : Nat := baseWord 51 50
theorem init51_50 : initialOK (boxAt 51 50) (cachedGrid 51 50) base51_50 = true ∧
    basicTree 51 50 base51_50 = true := by
  have h : (initialOK (boxAt 51 50) (cachedGrid 51 50) base51_50 &&
      basicTree 51 50 base51_50) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_50 : Prepared 51 50 := Or.inr ⟨base51_50,init51_50⟩
def base51_51 : Nat := baseWord 51 51
theorem init51_51 : initialOK (boxAt 51 51) (cachedGrid 51 51) base51_51 = true ∧
    basicTree 51 51 base51_51 = true := by
  have h : (initialOK (boxAt 51 51) (cachedGrid 51 51) base51_51 &&
      basicTree 51 51 base51_51) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_51 : Prepared 51 51 := Or.inr ⟨base51_51,init51_51⟩
def base51_52 : Nat := baseWord 51 52
theorem init51_52 : initialOK (boxAt 51 52) (cachedGrid 51 52) base51_52 = true ∧
    basicTree 51 52 base51_52 = true := by
  have h : (initialOK (boxAt 51 52) (cachedGrid 51 52) base51_52 &&
      basicTree 51 52 base51_52) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_52 : Prepared 51 52 := Or.inr ⟨base51_52,init51_52⟩
def base51_53 : Nat := baseWord 51 53
theorem init51_53 : initialOK (boxAt 51 53) (cachedGrid 51 53) base51_53 = true ∧
    basicTree 51 53 base51_53 = true := by
  have h : (initialOK (boxAt 51 53) (cachedGrid 51 53) base51_53 &&
      basicTree 51 53 base51_53) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_53 : Prepared 51 53 := Or.inr ⟨base51_53,init51_53⟩
def base51_54 : Nat := baseWord 51 54
theorem init51_54 : initialOK (boxAt 51 54) (cachedGrid 51 54) base51_54 = true ∧
    basicTree 51 54 base51_54 = true := by
  have h : (initialOK (boxAt 51 54) (cachedGrid 51 54) base51_54 &&
      basicTree 51 54 base51_54) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_54 : Prepared 51 54 := Or.inr ⟨base51_54,init51_54⟩
def base51_55 : Nat := baseWord 51 55
theorem init51_55 : initialOK (boxAt 51 55) (cachedGrid 51 55) base51_55 = true ∧
    basicTree 51 55 base51_55 = true := by
  have h : (initialOK (boxAt 51 55) (cachedGrid 51 55) base51_55 &&
      basicTree 51 55 base51_55) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_55 : Prepared 51 55 := Or.inr ⟨base51_55,init51_55⟩
def base51_56 : Nat := baseWord 51 56
theorem init51_56 : initialOK (boxAt 51 56) (cachedGrid 51 56) base51_56 = true ∧
    basicTree 51 56 base51_56 = true := by
  have h : (initialOK (boxAt 51 56) (cachedGrid 51 56) base51_56 &&
      basicTree 51 56 base51_56) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_56 : Prepared 51 56 := Or.inr ⟨base51_56,init51_56⟩
def base51_57 : Nat := baseWord 51 57
theorem init51_57 : initialOK (boxAt 51 57) (cachedGrid 51 57) base51_57 = true ∧
    basicTree 51 57 base51_57 = true := by
  have h : (initialOK (boxAt 51 57) (cachedGrid 51 57) base51_57 &&
      basicTree 51 57 base51_57) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_57 : Prepared 51 57 := Or.inr ⟨base51_57,init51_57⟩
def base51_58 : Nat := baseWord 51 58
theorem init51_58 : initialOK (boxAt 51 58) (cachedGrid 51 58) base51_58 = true ∧
    basicTree 51 58 base51_58 = true := by
  have h : (initialOK (boxAt 51 58) (cachedGrid 51 58) base51_58 &&
      basicTree 51 58 base51_58) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_58 : Prepared 51 58 := Or.inr ⟨base51_58,init51_58⟩
def base51_59 : Nat := baseWord 51 59
theorem init51_59 : initialOK (boxAt 51 59) (cachedGrid 51 59) base51_59 = true ∧
    basicTree 51 59 base51_59 = true := by
  have h : (initialOK (boxAt 51 59) (cachedGrid 51 59) base51_59 &&
      basicTree 51 59 base51_59) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_59 : Prepared 51 59 := Or.inr ⟨base51_59,init51_59⟩
def base51_60 : Nat := baseWord 51 60
theorem init51_60 : initialOK (boxAt 51 60) (cachedGrid 51 60) base51_60 = true ∧
    basicTree 51 60 base51_60 = true := by
  have h : (initialOK (boxAt 51 60) (cachedGrid 51 60) base51_60 &&
      basicTree 51 60 base51_60) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_60 : Prepared 51 60 := Or.inr ⟨base51_60,init51_60⟩
def base51_61 : Nat := baseWord 51 61
theorem init51_61 : initialOK (boxAt 51 61) (cachedGrid 51 61) base51_61 = true ∧
    basicTree 51 61 base51_61 = true := by
  have h : (initialOK (boxAt 51 61) (cachedGrid 51 61) base51_61 &&
      basicTree 51 61 base51_61) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_61 : Prepared 51 61 := Or.inr ⟨base51_61,init51_61⟩
def base51_62 : Nat := baseWord 51 62
theorem init51_62 : initialOK (boxAt 51 62) (cachedGrid 51 62) base51_62 = true ∧
    basicTree 51 62 base51_62 = true := by
  have h : (initialOK (boxAt 51 62) (cachedGrid 51 62) base51_62 &&
      basicTree 51 62 base51_62) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_62 : Prepared 51 62 := Or.inr ⟨base51_62,init51_62⟩
def base51_63 : Nat := baseWord 51 63
theorem init51_63 : initialOK (boxAt 51 63) (cachedGrid 51 63) base51_63 = true ∧
    basicTree 51 63 base51_63 = true := by
  have h : (initialOK (boxAt 51 63) (cachedGrid 51 63) base51_63 &&
      basicTree 51 63 base51_63) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_63 : Prepared 51 63 := Or.inr ⟨base51_63,init51_63⟩

end Stage8Universal.D512
