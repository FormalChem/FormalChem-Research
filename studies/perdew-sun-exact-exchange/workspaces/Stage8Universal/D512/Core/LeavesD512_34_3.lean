import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base34_48 : Nat := baseWord 34 48
theorem init34_48 : initialOK (boxAt 34 48) (cachedGrid 34 48) base34_48 = true ∧
    basicTree 34 48 base34_48 = true := by
  have h : (initialOK (boxAt 34 48) (cachedGrid 34 48) base34_48 &&
      basicTree 34 48 base34_48) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_48 : Prepared 34 48 := Or.inr ⟨base34_48,init34_48⟩
def base34_49 : Nat := baseWord 34 49
theorem init34_49 : initialOK (boxAt 34 49) (cachedGrid 34 49) base34_49 = true ∧
    basicTree 34 49 base34_49 = true := by
  have h : (initialOK (boxAt 34 49) (cachedGrid 34 49) base34_49 &&
      basicTree 34 49 base34_49) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_49 : Prepared 34 49 := Or.inr ⟨base34_49,init34_49⟩
def base34_50 : Nat := baseWord 34 50
theorem init34_50 : initialOK (boxAt 34 50) (cachedGrid 34 50) base34_50 = true ∧
    basicTree 34 50 base34_50 = true := by
  have h : (initialOK (boxAt 34 50) (cachedGrid 34 50) base34_50 &&
      basicTree 34 50 base34_50) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_50 : Prepared 34 50 := Or.inr ⟨base34_50,init34_50⟩
def base34_51 : Nat := baseWord 34 51
theorem init34_51 : initialOK (boxAt 34 51) (cachedGrid 34 51) base34_51 = true ∧
    basicTree 34 51 base34_51 = true := by
  have h : (initialOK (boxAt 34 51) (cachedGrid 34 51) base34_51 &&
      basicTree 34 51 base34_51) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_51 : Prepared 34 51 := Or.inr ⟨base34_51,init34_51⟩
def base34_52 : Nat := baseWord 34 52
theorem init34_52 : initialOK (boxAt 34 52) (cachedGrid 34 52) base34_52 = true ∧
    basicTree 34 52 base34_52 = true := by
  have h : (initialOK (boxAt 34 52) (cachedGrid 34 52) base34_52 &&
      basicTree 34 52 base34_52) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_52 : Prepared 34 52 := Or.inr ⟨base34_52,init34_52⟩
def base34_53 : Nat := baseWord 34 53
theorem init34_53 : initialOK (boxAt 34 53) (cachedGrid 34 53) base34_53 = true ∧
    basicTree 34 53 base34_53 = true := by
  have h : (initialOK (boxAt 34 53) (cachedGrid 34 53) base34_53 &&
      basicTree 34 53 base34_53) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_53 : Prepared 34 53 := Or.inr ⟨base34_53,init34_53⟩
def base34_54 : Nat := baseWord 34 54
theorem init34_54 : initialOK (boxAt 34 54) (cachedGrid 34 54) base34_54 = true ∧
    basicTree 34 54 base34_54 = true := by
  have h : (initialOK (boxAt 34 54) (cachedGrid 34 54) base34_54 &&
      basicTree 34 54 base34_54) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_54 : Prepared 34 54 := Or.inr ⟨base34_54,init34_54⟩
def base34_55 : Nat := baseWord 34 55
theorem init34_55 : initialOK (boxAt 34 55) (cachedGrid 34 55) base34_55 = true ∧
    basicTree 34 55 base34_55 = true := by
  have h : (initialOK (boxAt 34 55) (cachedGrid 34 55) base34_55 &&
      basicTree 34 55 base34_55) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_55 : Prepared 34 55 := Or.inr ⟨base34_55,init34_55⟩
def base34_56 : Nat := baseWord 34 56
theorem init34_56 : initialOK (boxAt 34 56) (cachedGrid 34 56) base34_56 = true ∧
    basicTree 34 56 base34_56 = true := by
  have h : (initialOK (boxAt 34 56) (cachedGrid 34 56) base34_56 &&
      basicTree 34 56 base34_56) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_56 : Prepared 34 56 := Or.inr ⟨base34_56,init34_56⟩
def base34_57 : Nat := baseWord 34 57
theorem init34_57 : initialOK (boxAt 34 57) (cachedGrid 34 57) base34_57 = true ∧
    basicTree 34 57 base34_57 = true := by
  have h : (initialOK (boxAt 34 57) (cachedGrid 34 57) base34_57 &&
      basicTree 34 57 base34_57) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_57 : Prepared 34 57 := Or.inr ⟨base34_57,init34_57⟩
def base34_58 : Nat := baseWord 34 58
theorem init34_58 : initialOK (boxAt 34 58) (cachedGrid 34 58) base34_58 = true ∧
    basicTree 34 58 base34_58 = true := by
  have h : (initialOK (boxAt 34 58) (cachedGrid 34 58) base34_58 &&
      basicTree 34 58 base34_58) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_58 : Prepared 34 58 := Or.inr ⟨base34_58,init34_58⟩
def base34_59 : Nat := baseWord 34 59
theorem init34_59 : initialOK (boxAt 34 59) (cachedGrid 34 59) base34_59 = true ∧
    basicTree 34 59 base34_59 = true := by
  have h : (initialOK (boxAt 34 59) (cachedGrid 34 59) base34_59 &&
      basicTree 34 59 base34_59) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_59 : Prepared 34 59 := Or.inr ⟨base34_59,init34_59⟩
def base34_60 : Nat := baseWord 34 60
theorem init34_60 : initialOK (boxAt 34 60) (cachedGrid 34 60) base34_60 = true ∧
    basicTree 34 60 base34_60 = true := by
  have h : (initialOK (boxAt 34 60) (cachedGrid 34 60) base34_60 &&
      basicTree 34 60 base34_60) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_60 : Prepared 34 60 := Or.inr ⟨base34_60,init34_60⟩
def base34_61 : Nat := baseWord 34 61
theorem init34_61 : initialOK (boxAt 34 61) (cachedGrid 34 61) base34_61 = true ∧
    basicTree 34 61 base34_61 = true := by
  have h : (initialOK (boxAt 34 61) (cachedGrid 34 61) base34_61 &&
      basicTree 34 61 base34_61) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_61 : Prepared 34 61 := Or.inr ⟨base34_61,init34_61⟩
def base34_62 : Nat := baseWord 34 62
theorem init34_62 : initialOK (boxAt 34 62) (cachedGrid 34 62) base34_62 = true ∧
    basicTree 34 62 base34_62 = true := by
  have h : (initialOK (boxAt 34 62) (cachedGrid 34 62) base34_62 &&
      basicTree 34 62 base34_62) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_62 : Prepared 34 62 := Or.inr ⟨base34_62,init34_62⟩
def base34_63 : Nat := baseWord 34 63
theorem init34_63 : initialOK (boxAt 34 63) (cachedGrid 34 63) base34_63 = true ∧
    basicTree 34 63 base34_63 = true := by
  have h : (initialOK (boxAt 34 63) (cachedGrid 34 63) base34_63 &&
      basicTree 34 63 base34_63) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_63 : Prepared 34 63 := Or.inr ⟨base34_63,init34_63⟩

end Stage8Universal.D512
