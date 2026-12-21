import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base40_48 : Nat := baseWord 40 48
theorem init40_48 : initialOK (boxAt 40 48) (cachedGrid 40 48) base40_48 = true ∧
    basicTree 40 48 base40_48 = true := by
  have h : (initialOK (boxAt 40 48) (cachedGrid 40 48) base40_48 &&
      basicTree 40 48 base40_48) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_48 : Prepared 40 48 := Or.inr ⟨base40_48,init40_48⟩
def base40_49 : Nat := baseWord 40 49
theorem init40_49 : initialOK (boxAt 40 49) (cachedGrid 40 49) base40_49 = true ∧
    basicTree 40 49 base40_49 = true := by
  have h : (initialOK (boxAt 40 49) (cachedGrid 40 49) base40_49 &&
      basicTree 40 49 base40_49) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_49 : Prepared 40 49 := Or.inr ⟨base40_49,init40_49⟩
def base40_50 : Nat := baseWord 40 50
theorem init40_50 : initialOK (boxAt 40 50) (cachedGrid 40 50) base40_50 = true ∧
    basicTree 40 50 base40_50 = true := by
  have h : (initialOK (boxAt 40 50) (cachedGrid 40 50) base40_50 &&
      basicTree 40 50 base40_50) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_50 : Prepared 40 50 := Or.inr ⟨base40_50,init40_50⟩
def base40_51 : Nat := baseWord 40 51
theorem init40_51 : initialOK (boxAt 40 51) (cachedGrid 40 51) base40_51 = true ∧
    basicTree 40 51 base40_51 = true := by
  have h : (initialOK (boxAt 40 51) (cachedGrid 40 51) base40_51 &&
      basicTree 40 51 base40_51) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_51 : Prepared 40 51 := Or.inr ⟨base40_51,init40_51⟩
def base40_52 : Nat := baseWord 40 52
theorem init40_52 : initialOK (boxAt 40 52) (cachedGrid 40 52) base40_52 = true ∧
    basicTree 40 52 base40_52 = true := by
  have h : (initialOK (boxAt 40 52) (cachedGrid 40 52) base40_52 &&
      basicTree 40 52 base40_52) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_52 : Prepared 40 52 := Or.inr ⟨base40_52,init40_52⟩
def base40_53 : Nat := baseWord 40 53
theorem init40_53 : initialOK (boxAt 40 53) (cachedGrid 40 53) base40_53 = true ∧
    basicTree 40 53 base40_53 = true := by
  have h : (initialOK (boxAt 40 53) (cachedGrid 40 53) base40_53 &&
      basicTree 40 53 base40_53) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_53 : Prepared 40 53 := Or.inr ⟨base40_53,init40_53⟩
def base40_54 : Nat := baseWord 40 54
theorem init40_54 : initialOK (boxAt 40 54) (cachedGrid 40 54) base40_54 = true ∧
    basicTree 40 54 base40_54 = true := by
  have h : (initialOK (boxAt 40 54) (cachedGrid 40 54) base40_54 &&
      basicTree 40 54 base40_54) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_54 : Prepared 40 54 := Or.inr ⟨base40_54,init40_54⟩
def base40_55 : Nat := baseWord 40 55
theorem init40_55 : initialOK (boxAt 40 55) (cachedGrid 40 55) base40_55 = true ∧
    basicTree 40 55 base40_55 = true := by
  have h : (initialOK (boxAt 40 55) (cachedGrid 40 55) base40_55 &&
      basicTree 40 55 base40_55) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_55 : Prepared 40 55 := Or.inr ⟨base40_55,init40_55⟩
def base40_56 : Nat := baseWord 40 56
theorem init40_56 : initialOK (boxAt 40 56) (cachedGrid 40 56) base40_56 = true ∧
    basicTree 40 56 base40_56 = true := by
  have h : (initialOK (boxAt 40 56) (cachedGrid 40 56) base40_56 &&
      basicTree 40 56 base40_56) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_56 : Prepared 40 56 := Or.inr ⟨base40_56,init40_56⟩
def base40_57 : Nat := baseWord 40 57
theorem init40_57 : initialOK (boxAt 40 57) (cachedGrid 40 57) base40_57 = true ∧
    basicTree 40 57 base40_57 = true := by
  have h : (initialOK (boxAt 40 57) (cachedGrid 40 57) base40_57 &&
      basicTree 40 57 base40_57) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_57 : Prepared 40 57 := Or.inr ⟨base40_57,init40_57⟩
def base40_58 : Nat := baseWord 40 58
theorem init40_58 : initialOK (boxAt 40 58) (cachedGrid 40 58) base40_58 = true ∧
    basicTree 40 58 base40_58 = true := by
  have h : (initialOK (boxAt 40 58) (cachedGrid 40 58) base40_58 &&
      basicTree 40 58 base40_58) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_58 : Prepared 40 58 := Or.inr ⟨base40_58,init40_58⟩
def base40_59 : Nat := baseWord 40 59
theorem init40_59 : initialOK (boxAt 40 59) (cachedGrid 40 59) base40_59 = true ∧
    basicTree 40 59 base40_59 = true := by
  have h : (initialOK (boxAt 40 59) (cachedGrid 40 59) base40_59 &&
      basicTree 40 59 base40_59) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_59 : Prepared 40 59 := Or.inr ⟨base40_59,init40_59⟩
def base40_60 : Nat := baseWord 40 60
theorem init40_60 : initialOK (boxAt 40 60) (cachedGrid 40 60) base40_60 = true ∧
    basicTree 40 60 base40_60 = true := by
  have h : (initialOK (boxAt 40 60) (cachedGrid 40 60) base40_60 &&
      basicTree 40 60 base40_60) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_60 : Prepared 40 60 := Or.inr ⟨base40_60,init40_60⟩
def base40_61 : Nat := baseWord 40 61
theorem init40_61 : initialOK (boxAt 40 61) (cachedGrid 40 61) base40_61 = true ∧
    basicTree 40 61 base40_61 = true := by
  have h : (initialOK (boxAt 40 61) (cachedGrid 40 61) base40_61 &&
      basicTree 40 61 base40_61) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_61 : Prepared 40 61 := Or.inr ⟨base40_61,init40_61⟩
def base40_62 : Nat := baseWord 40 62
theorem init40_62 : initialOK (boxAt 40 62) (cachedGrid 40 62) base40_62 = true ∧
    basicTree 40 62 base40_62 = true := by
  have h : (initialOK (boxAt 40 62) (cachedGrid 40 62) base40_62 &&
      basicTree 40 62 base40_62) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_62 : Prepared 40 62 := Or.inr ⟨base40_62,init40_62⟩
def base40_63 : Nat := baseWord 40 63
theorem init40_63 : initialOK (boxAt 40 63) (cachedGrid 40 63) base40_63 = true ∧
    basicTree 40 63 base40_63 = true := by
  have h : (initialOK (boxAt 40 63) (cachedGrid 40 63) base40_63 &&
      basicTree 40 63 base40_63) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_63 : Prepared 40 63 := Or.inr ⟨base40_63,init40_63⟩

end Stage8Universal.D512
