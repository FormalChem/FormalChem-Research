import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base63_48 : Nat := baseWord 63 48
theorem init63_48 : initialOK (boxAt 63 48) (cachedGrid 63 48) base63_48 = true ∧
    basicTree 63 48 base63_48 = true := by
  have h : (initialOK (boxAt 63 48) (cachedGrid 63 48) base63_48 &&
      basicTree 63 48 base63_48) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_48 : Prepared 63 48 := Or.inr ⟨base63_48,init63_48⟩
def base63_49 : Nat := baseWord 63 49
theorem init63_49 : initialOK (boxAt 63 49) (cachedGrid 63 49) base63_49 = true ∧
    basicTree 63 49 base63_49 = true := by
  have h : (initialOK (boxAt 63 49) (cachedGrid 63 49) base63_49 &&
      basicTree 63 49 base63_49) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_49 : Prepared 63 49 := Or.inr ⟨base63_49,init63_49⟩
def base63_50 : Nat := baseWord 63 50
theorem init63_50 : initialOK (boxAt 63 50) (cachedGrid 63 50) base63_50 = true ∧
    basicTree 63 50 base63_50 = true := by
  have h : (initialOK (boxAt 63 50) (cachedGrid 63 50) base63_50 &&
      basicTree 63 50 base63_50) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_50 : Prepared 63 50 := Or.inr ⟨base63_50,init63_50⟩
def base63_51 : Nat := baseWord 63 51
theorem init63_51 : initialOK (boxAt 63 51) (cachedGrid 63 51) base63_51 = true ∧
    basicTree 63 51 base63_51 = true := by
  have h : (initialOK (boxAt 63 51) (cachedGrid 63 51) base63_51 &&
      basicTree 63 51 base63_51) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_51 : Prepared 63 51 := Or.inr ⟨base63_51,init63_51⟩
def base63_52 : Nat := baseWord 63 52
theorem init63_52 : initialOK (boxAt 63 52) (cachedGrid 63 52) base63_52 = true ∧
    basicTree 63 52 base63_52 = true := by
  have h : (initialOK (boxAt 63 52) (cachedGrid 63 52) base63_52 &&
      basicTree 63 52 base63_52) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_52 : Prepared 63 52 := Or.inr ⟨base63_52,init63_52⟩
def base63_53 : Nat := baseWord 63 53
theorem init63_53 : initialOK (boxAt 63 53) (cachedGrid 63 53) base63_53 = true ∧
    basicTree 63 53 base63_53 = true := by
  have h : (initialOK (boxAt 63 53) (cachedGrid 63 53) base63_53 &&
      basicTree 63 53 base63_53) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_53 : Prepared 63 53 := Or.inr ⟨base63_53,init63_53⟩
def base63_54 : Nat := baseWord 63 54
theorem init63_54 : initialOK (boxAt 63 54) (cachedGrid 63 54) base63_54 = true ∧
    basicTree 63 54 base63_54 = true := by
  have h : (initialOK (boxAt 63 54) (cachedGrid 63 54) base63_54 &&
      basicTree 63 54 base63_54) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_54 : Prepared 63 54 := Or.inr ⟨base63_54,init63_54⟩
def base63_55 : Nat := baseWord 63 55
theorem init63_55 : initialOK (boxAt 63 55) (cachedGrid 63 55) base63_55 = true ∧
    basicTree 63 55 base63_55 = true := by
  have h : (initialOK (boxAt 63 55) (cachedGrid 63 55) base63_55 &&
      basicTree 63 55 base63_55) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_55 : Prepared 63 55 := Or.inr ⟨base63_55,init63_55⟩
def base63_56 : Nat := baseWord 63 56
theorem init63_56 : initialOK (boxAt 63 56) (cachedGrid 63 56) base63_56 = true ∧
    basicTree 63 56 base63_56 = true := by
  have h : (initialOK (boxAt 63 56) (cachedGrid 63 56) base63_56 &&
      basicTree 63 56 base63_56) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_56 : Prepared 63 56 := Or.inr ⟨base63_56,init63_56⟩
def base63_57 : Nat := baseWord 63 57
theorem init63_57 : initialOK (boxAt 63 57) (cachedGrid 63 57) base63_57 = true ∧
    basicTree 63 57 base63_57 = true := by
  have h : (initialOK (boxAt 63 57) (cachedGrid 63 57) base63_57 &&
      basicTree 63 57 base63_57) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_57 : Prepared 63 57 := Or.inr ⟨base63_57,init63_57⟩
def base63_58 : Nat := baseWord 63 58
theorem init63_58 : initialOK (boxAt 63 58) (cachedGrid 63 58) base63_58 = true ∧
    basicTree 63 58 base63_58 = true := by
  have h : (initialOK (boxAt 63 58) (cachedGrid 63 58) base63_58 &&
      basicTree 63 58 base63_58) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_58 : Prepared 63 58 := Or.inr ⟨base63_58,init63_58⟩
def base63_59 : Nat := baseWord 63 59
theorem init63_59 : initialOK (boxAt 63 59) (cachedGrid 63 59) base63_59 = true ∧
    basicTree 63 59 base63_59 = true := by
  have h : (initialOK (boxAt 63 59) (cachedGrid 63 59) base63_59 &&
      basicTree 63 59 base63_59) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_59 : Prepared 63 59 := Or.inr ⟨base63_59,init63_59⟩
def base63_60 : Nat := baseWord 63 60
theorem init63_60 : initialOK (boxAt 63 60) (cachedGrid 63 60) base63_60 = true ∧
    basicTree 63 60 base63_60 = true := by
  have h : (initialOK (boxAt 63 60) (cachedGrid 63 60) base63_60 &&
      basicTree 63 60 base63_60) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_60 : Prepared 63 60 := Or.inr ⟨base63_60,init63_60⟩
def base63_61 : Nat := baseWord 63 61
theorem init63_61 : initialOK (boxAt 63 61) (cachedGrid 63 61) base63_61 = true ∧
    basicTree 63 61 base63_61 = true := by
  have h : (initialOK (boxAt 63 61) (cachedGrid 63 61) base63_61 &&
      basicTree 63 61 base63_61) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_61 : Prepared 63 61 := Or.inr ⟨base63_61,init63_61⟩
def base63_62 : Nat := baseWord 63 62
theorem init63_62 : initialOK (boxAt 63 62) (cachedGrid 63 62) base63_62 = true ∧
    basicTree 63 62 base63_62 = true := by
  have h : (initialOK (boxAt 63 62) (cachedGrid 63 62) base63_62 &&
      basicTree 63 62 base63_62) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_62 : Prepared 63 62 := Or.inr ⟨base63_62,init63_62⟩
def base63_63 : Nat := baseWord 63 63
theorem init63_63 : initialOK (boxAt 63 63) (cachedGrid 63 63) base63_63 = true ∧
    basicTree 63 63 base63_63 = true := by
  have h : (initialOK (boxAt 63 63) (cachedGrid 63 63) base63_63 &&
      basicTree 63 63 base63_63) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_63 : Prepared 63 63 := Or.inr ⟨base63_63,init63_63⟩

end Stage8Universal.D512
