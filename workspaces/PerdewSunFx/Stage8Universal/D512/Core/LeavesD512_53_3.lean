import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base53_48 : Nat := baseWord 53 48
theorem init53_48 : initialOK (boxAt 53 48) (cachedGrid 53 48) base53_48 = true ∧
    basicTree 53 48 base53_48 = true := by
  have h : (initialOK (boxAt 53 48) (cachedGrid 53 48) base53_48 &&
      basicTree 53 48 base53_48) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_48 : Prepared 53 48 := Or.inr ⟨base53_48,init53_48⟩
def base53_49 : Nat := baseWord 53 49
theorem init53_49 : initialOK (boxAt 53 49) (cachedGrid 53 49) base53_49 = true ∧
    basicTree 53 49 base53_49 = true := by
  have h : (initialOK (boxAt 53 49) (cachedGrid 53 49) base53_49 &&
      basicTree 53 49 base53_49) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_49 : Prepared 53 49 := Or.inr ⟨base53_49,init53_49⟩
def base53_50 : Nat := baseWord 53 50
theorem init53_50 : initialOK (boxAt 53 50) (cachedGrid 53 50) base53_50 = true ∧
    basicTree 53 50 base53_50 = true := by
  have h : (initialOK (boxAt 53 50) (cachedGrid 53 50) base53_50 &&
      basicTree 53 50 base53_50) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_50 : Prepared 53 50 := Or.inr ⟨base53_50,init53_50⟩
def base53_51 : Nat := baseWord 53 51
theorem init53_51 : initialOK (boxAt 53 51) (cachedGrid 53 51) base53_51 = true ∧
    basicTree 53 51 base53_51 = true := by
  have h : (initialOK (boxAt 53 51) (cachedGrid 53 51) base53_51 &&
      basicTree 53 51 base53_51) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_51 : Prepared 53 51 := Or.inr ⟨base53_51,init53_51⟩
def base53_52 : Nat := baseWord 53 52
theorem init53_52 : initialOK (boxAt 53 52) (cachedGrid 53 52) base53_52 = true ∧
    basicTree 53 52 base53_52 = true := by
  have h : (initialOK (boxAt 53 52) (cachedGrid 53 52) base53_52 &&
      basicTree 53 52 base53_52) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_52 : Prepared 53 52 := Or.inr ⟨base53_52,init53_52⟩
def base53_53 : Nat := baseWord 53 53
theorem init53_53 : initialOK (boxAt 53 53) (cachedGrid 53 53) base53_53 = true ∧
    basicTree 53 53 base53_53 = true := by
  have h : (initialOK (boxAt 53 53) (cachedGrid 53 53) base53_53 &&
      basicTree 53 53 base53_53) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_53 : Prepared 53 53 := Or.inr ⟨base53_53,init53_53⟩
def base53_54 : Nat := baseWord 53 54
theorem init53_54 : initialOK (boxAt 53 54) (cachedGrid 53 54) base53_54 = true ∧
    basicTree 53 54 base53_54 = true := by
  have h : (initialOK (boxAt 53 54) (cachedGrid 53 54) base53_54 &&
      basicTree 53 54 base53_54) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_54 : Prepared 53 54 := Or.inr ⟨base53_54,init53_54⟩
def base53_55 : Nat := baseWord 53 55
theorem init53_55 : initialOK (boxAt 53 55) (cachedGrid 53 55) base53_55 = true ∧
    basicTree 53 55 base53_55 = true := by
  have h : (initialOK (boxAt 53 55) (cachedGrid 53 55) base53_55 &&
      basicTree 53 55 base53_55) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_55 : Prepared 53 55 := Or.inr ⟨base53_55,init53_55⟩
def base53_56 : Nat := baseWord 53 56
theorem init53_56 : initialOK (boxAt 53 56) (cachedGrid 53 56) base53_56 = true ∧
    basicTree 53 56 base53_56 = true := by
  have h : (initialOK (boxAt 53 56) (cachedGrid 53 56) base53_56 &&
      basicTree 53 56 base53_56) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_56 : Prepared 53 56 := Or.inr ⟨base53_56,init53_56⟩
def base53_57 : Nat := baseWord 53 57
theorem init53_57 : initialOK (boxAt 53 57) (cachedGrid 53 57) base53_57 = true ∧
    basicTree 53 57 base53_57 = true := by
  have h : (initialOK (boxAt 53 57) (cachedGrid 53 57) base53_57 &&
      basicTree 53 57 base53_57) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_57 : Prepared 53 57 := Or.inr ⟨base53_57,init53_57⟩
def base53_58 : Nat := baseWord 53 58
theorem init53_58 : initialOK (boxAt 53 58) (cachedGrid 53 58) base53_58 = true ∧
    basicTree 53 58 base53_58 = true := by
  have h : (initialOK (boxAt 53 58) (cachedGrid 53 58) base53_58 &&
      basicTree 53 58 base53_58) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_58 : Prepared 53 58 := Or.inr ⟨base53_58,init53_58⟩
def base53_59 : Nat := baseWord 53 59
theorem init53_59 : initialOK (boxAt 53 59) (cachedGrid 53 59) base53_59 = true ∧
    basicTree 53 59 base53_59 = true := by
  have h : (initialOK (boxAt 53 59) (cachedGrid 53 59) base53_59 &&
      basicTree 53 59 base53_59) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_59 : Prepared 53 59 := Or.inr ⟨base53_59,init53_59⟩
def base53_60 : Nat := baseWord 53 60
theorem init53_60 : initialOK (boxAt 53 60) (cachedGrid 53 60) base53_60 = true ∧
    basicTree 53 60 base53_60 = true := by
  have h : (initialOK (boxAt 53 60) (cachedGrid 53 60) base53_60 &&
      basicTree 53 60 base53_60) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_60 : Prepared 53 60 := Or.inr ⟨base53_60,init53_60⟩
def base53_61 : Nat := baseWord 53 61
theorem init53_61 : initialOK (boxAt 53 61) (cachedGrid 53 61) base53_61 = true ∧
    basicTree 53 61 base53_61 = true := by
  have h : (initialOK (boxAt 53 61) (cachedGrid 53 61) base53_61 &&
      basicTree 53 61 base53_61) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_61 : Prepared 53 61 := Or.inr ⟨base53_61,init53_61⟩
def base53_62 : Nat := baseWord 53 62
theorem init53_62 : initialOK (boxAt 53 62) (cachedGrid 53 62) base53_62 = true ∧
    basicTree 53 62 base53_62 = true := by
  have h : (initialOK (boxAt 53 62) (cachedGrid 53 62) base53_62 &&
      basicTree 53 62 base53_62) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_62 : Prepared 53 62 := Or.inr ⟨base53_62,init53_62⟩
def base53_63 : Nat := baseWord 53 63
theorem init53_63 : initialOK (boxAt 53 63) (cachedGrid 53 63) base53_63 = true ∧
    basicTree 53 63 base53_63 = true := by
  have h : (initialOK (boxAt 53 63) (cachedGrid 53 63) base53_63 &&
      basicTree 53 63 base53_63) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_63 : Prepared 53 63 := Or.inr ⟨base53_63,init53_63⟩

end Stage8Universal.D512
