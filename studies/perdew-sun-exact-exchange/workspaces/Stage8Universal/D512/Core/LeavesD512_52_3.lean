import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base52_48 : Nat := baseWord 52 48
theorem init52_48 : initialOK (boxAt 52 48) (cachedGrid 52 48) base52_48 = true ∧
    basicTree 52 48 base52_48 = true := by
  have h : (initialOK (boxAt 52 48) (cachedGrid 52 48) base52_48 &&
      basicTree 52 48 base52_48) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_48 : Prepared 52 48 := Or.inr ⟨base52_48,init52_48⟩
def base52_49 : Nat := baseWord 52 49
theorem init52_49 : initialOK (boxAt 52 49) (cachedGrid 52 49) base52_49 = true ∧
    basicTree 52 49 base52_49 = true := by
  have h : (initialOK (boxAt 52 49) (cachedGrid 52 49) base52_49 &&
      basicTree 52 49 base52_49) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_49 : Prepared 52 49 := Or.inr ⟨base52_49,init52_49⟩
def base52_50 : Nat := baseWord 52 50
theorem init52_50 : initialOK (boxAt 52 50) (cachedGrid 52 50) base52_50 = true ∧
    basicTree 52 50 base52_50 = true := by
  have h : (initialOK (boxAt 52 50) (cachedGrid 52 50) base52_50 &&
      basicTree 52 50 base52_50) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_50 : Prepared 52 50 := Or.inr ⟨base52_50,init52_50⟩
def base52_51 : Nat := baseWord 52 51
theorem init52_51 : initialOK (boxAt 52 51) (cachedGrid 52 51) base52_51 = true ∧
    basicTree 52 51 base52_51 = true := by
  have h : (initialOK (boxAt 52 51) (cachedGrid 52 51) base52_51 &&
      basicTree 52 51 base52_51) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_51 : Prepared 52 51 := Or.inr ⟨base52_51,init52_51⟩
def base52_52 : Nat := baseWord 52 52
theorem init52_52 : initialOK (boxAt 52 52) (cachedGrid 52 52) base52_52 = true ∧
    basicTree 52 52 base52_52 = true := by
  have h : (initialOK (boxAt 52 52) (cachedGrid 52 52) base52_52 &&
      basicTree 52 52 base52_52) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_52 : Prepared 52 52 := Or.inr ⟨base52_52,init52_52⟩
def base52_53 : Nat := baseWord 52 53
theorem init52_53 : initialOK (boxAt 52 53) (cachedGrid 52 53) base52_53 = true ∧
    basicTree 52 53 base52_53 = true := by
  have h : (initialOK (boxAt 52 53) (cachedGrid 52 53) base52_53 &&
      basicTree 52 53 base52_53) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_53 : Prepared 52 53 := Or.inr ⟨base52_53,init52_53⟩
def base52_54 : Nat := baseWord 52 54
theorem init52_54 : initialOK (boxAt 52 54) (cachedGrid 52 54) base52_54 = true ∧
    basicTree 52 54 base52_54 = true := by
  have h : (initialOK (boxAt 52 54) (cachedGrid 52 54) base52_54 &&
      basicTree 52 54 base52_54) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_54 : Prepared 52 54 := Or.inr ⟨base52_54,init52_54⟩
def base52_55 : Nat := baseWord 52 55
theorem init52_55 : initialOK (boxAt 52 55) (cachedGrid 52 55) base52_55 = true ∧
    basicTree 52 55 base52_55 = true := by
  have h : (initialOK (boxAt 52 55) (cachedGrid 52 55) base52_55 &&
      basicTree 52 55 base52_55) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_55 : Prepared 52 55 := Or.inr ⟨base52_55,init52_55⟩
def base52_56 : Nat := baseWord 52 56
theorem init52_56 : initialOK (boxAt 52 56) (cachedGrid 52 56) base52_56 = true ∧
    basicTree 52 56 base52_56 = true := by
  have h : (initialOK (boxAt 52 56) (cachedGrid 52 56) base52_56 &&
      basicTree 52 56 base52_56) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_56 : Prepared 52 56 := Or.inr ⟨base52_56,init52_56⟩
def base52_57 : Nat := baseWord 52 57
theorem init52_57 : initialOK (boxAt 52 57) (cachedGrid 52 57) base52_57 = true ∧
    basicTree 52 57 base52_57 = true := by
  have h : (initialOK (boxAt 52 57) (cachedGrid 52 57) base52_57 &&
      basicTree 52 57 base52_57) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_57 : Prepared 52 57 := Or.inr ⟨base52_57,init52_57⟩
def base52_58 : Nat := baseWord 52 58
theorem init52_58 : initialOK (boxAt 52 58) (cachedGrid 52 58) base52_58 = true ∧
    basicTree 52 58 base52_58 = true := by
  have h : (initialOK (boxAt 52 58) (cachedGrid 52 58) base52_58 &&
      basicTree 52 58 base52_58) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_58 : Prepared 52 58 := Or.inr ⟨base52_58,init52_58⟩
def base52_59 : Nat := baseWord 52 59
theorem init52_59 : initialOK (boxAt 52 59) (cachedGrid 52 59) base52_59 = true ∧
    basicTree 52 59 base52_59 = true := by
  have h : (initialOK (boxAt 52 59) (cachedGrid 52 59) base52_59 &&
      basicTree 52 59 base52_59) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_59 : Prepared 52 59 := Or.inr ⟨base52_59,init52_59⟩
def base52_60 : Nat := baseWord 52 60
theorem init52_60 : initialOK (boxAt 52 60) (cachedGrid 52 60) base52_60 = true ∧
    basicTree 52 60 base52_60 = true := by
  have h : (initialOK (boxAt 52 60) (cachedGrid 52 60) base52_60 &&
      basicTree 52 60 base52_60) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_60 : Prepared 52 60 := Or.inr ⟨base52_60,init52_60⟩
def base52_61 : Nat := baseWord 52 61
theorem init52_61 : initialOK (boxAt 52 61) (cachedGrid 52 61) base52_61 = true ∧
    basicTree 52 61 base52_61 = true := by
  have h : (initialOK (boxAt 52 61) (cachedGrid 52 61) base52_61 &&
      basicTree 52 61 base52_61) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_61 : Prepared 52 61 := Or.inr ⟨base52_61,init52_61⟩
def base52_62 : Nat := baseWord 52 62
theorem init52_62 : initialOK (boxAt 52 62) (cachedGrid 52 62) base52_62 = true ∧
    basicTree 52 62 base52_62 = true := by
  have h : (initialOK (boxAt 52 62) (cachedGrid 52 62) base52_62 &&
      basicTree 52 62 base52_62) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_62 : Prepared 52 62 := Or.inr ⟨base52_62,init52_62⟩
def base52_63 : Nat := baseWord 52 63
theorem init52_63 : initialOK (boxAt 52 63) (cachedGrid 52 63) base52_63 = true ∧
    basicTree 52 63 base52_63 = true := by
  have h : (initialOK (boxAt 52 63) (cachedGrid 52 63) base52_63 &&
      basicTree 52 63 base52_63) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_63 : Prepared 52 63 := Or.inr ⟨base52_63,init52_63⟩

end Stage8Universal.D512
