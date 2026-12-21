import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base28_48 : Nat := baseWord 28 48
theorem init28_48 : initialOK (boxAt 28 48) (cachedGrid 28 48) base28_48 = true ∧
    basicTree 28 48 base28_48 = true := by
  have h : (initialOK (boxAt 28 48) (cachedGrid 28 48) base28_48 &&
      basicTree 28 48 base28_48) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_48 : Prepared 28 48 := Or.inr ⟨base28_48,init28_48⟩
def base28_49 : Nat := baseWord 28 49
theorem init28_49 : initialOK (boxAt 28 49) (cachedGrid 28 49) base28_49 = true ∧
    basicTree 28 49 base28_49 = true := by
  have h : (initialOK (boxAt 28 49) (cachedGrid 28 49) base28_49 &&
      basicTree 28 49 base28_49) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_49 : Prepared 28 49 := Or.inr ⟨base28_49,init28_49⟩
def base28_50 : Nat := baseWord 28 50
theorem init28_50 : initialOK (boxAt 28 50) (cachedGrid 28 50) base28_50 = true ∧
    basicTree 28 50 base28_50 = true := by
  have h : (initialOK (boxAt 28 50) (cachedGrid 28 50) base28_50 &&
      basicTree 28 50 base28_50) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_50 : Prepared 28 50 := Or.inr ⟨base28_50,init28_50⟩
def base28_51 : Nat := baseWord 28 51
theorem init28_51 : initialOK (boxAt 28 51) (cachedGrid 28 51) base28_51 = true ∧
    basicTree 28 51 base28_51 = true := by
  have h : (initialOK (boxAt 28 51) (cachedGrid 28 51) base28_51 &&
      basicTree 28 51 base28_51) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_51 : Prepared 28 51 := Or.inr ⟨base28_51,init28_51⟩
def base28_52 : Nat := baseWord 28 52
theorem init28_52 : initialOK (boxAt 28 52) (cachedGrid 28 52) base28_52 = true ∧
    basicTree 28 52 base28_52 = true := by
  have h : (initialOK (boxAt 28 52) (cachedGrid 28 52) base28_52 &&
      basicTree 28 52 base28_52) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_52 : Prepared 28 52 := Or.inr ⟨base28_52,init28_52⟩
def base28_53 : Nat := baseWord 28 53
theorem init28_53 : initialOK (boxAt 28 53) (cachedGrid 28 53) base28_53 = true ∧
    basicTree 28 53 base28_53 = true := by
  have h : (initialOK (boxAt 28 53) (cachedGrid 28 53) base28_53 &&
      basicTree 28 53 base28_53) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_53 : Prepared 28 53 := Or.inr ⟨base28_53,init28_53⟩
def base28_54 : Nat := baseWord 28 54
theorem init28_54 : initialOK (boxAt 28 54) (cachedGrid 28 54) base28_54 = true ∧
    basicTree 28 54 base28_54 = true := by
  have h : (initialOK (boxAt 28 54) (cachedGrid 28 54) base28_54 &&
      basicTree 28 54 base28_54) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_54 : Prepared 28 54 := Or.inr ⟨base28_54,init28_54⟩
def base28_55 : Nat := baseWord 28 55
theorem init28_55 : initialOK (boxAt 28 55) (cachedGrid 28 55) base28_55 = true ∧
    basicTree 28 55 base28_55 = true := by
  have h : (initialOK (boxAt 28 55) (cachedGrid 28 55) base28_55 &&
      basicTree 28 55 base28_55) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_55 : Prepared 28 55 := Or.inr ⟨base28_55,init28_55⟩
def base28_56 : Nat := baseWord 28 56
theorem init28_56 : initialOK (boxAt 28 56) (cachedGrid 28 56) base28_56 = true ∧
    basicTree 28 56 base28_56 = true := by
  have h : (initialOK (boxAt 28 56) (cachedGrid 28 56) base28_56 &&
      basicTree 28 56 base28_56) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_56 : Prepared 28 56 := Or.inr ⟨base28_56,init28_56⟩
def base28_57 : Nat := baseWord 28 57
theorem init28_57 : initialOK (boxAt 28 57) (cachedGrid 28 57) base28_57 = true ∧
    basicTree 28 57 base28_57 = true := by
  have h : (initialOK (boxAt 28 57) (cachedGrid 28 57) base28_57 &&
      basicTree 28 57 base28_57) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_57 : Prepared 28 57 := Or.inr ⟨base28_57,init28_57⟩
def base28_58 : Nat := baseWord 28 58
theorem init28_58 : initialOK (boxAt 28 58) (cachedGrid 28 58) base28_58 = true ∧
    basicTree 28 58 base28_58 = true := by
  have h : (initialOK (boxAt 28 58) (cachedGrid 28 58) base28_58 &&
      basicTree 28 58 base28_58) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_58 : Prepared 28 58 := Or.inr ⟨base28_58,init28_58⟩
def base28_59 : Nat := baseWord 28 59
theorem init28_59 : initialOK (boxAt 28 59) (cachedGrid 28 59) base28_59 = true ∧
    basicTree 28 59 base28_59 = true := by
  have h : (initialOK (boxAt 28 59) (cachedGrid 28 59) base28_59 &&
      basicTree 28 59 base28_59) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_59 : Prepared 28 59 := Or.inr ⟨base28_59,init28_59⟩
def base28_60 : Nat := baseWord 28 60
theorem init28_60 : initialOK (boxAt 28 60) (cachedGrid 28 60) base28_60 = true ∧
    basicTree 28 60 base28_60 = true := by
  have h : (initialOK (boxAt 28 60) (cachedGrid 28 60) base28_60 &&
      basicTree 28 60 base28_60) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_60 : Prepared 28 60 := Or.inr ⟨base28_60,init28_60⟩
def base28_61 : Nat := baseWord 28 61
theorem init28_61 : initialOK (boxAt 28 61) (cachedGrid 28 61) base28_61 = true ∧
    basicTree 28 61 base28_61 = true := by
  have h : (initialOK (boxAt 28 61) (cachedGrid 28 61) base28_61 &&
      basicTree 28 61 base28_61) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_61 : Prepared 28 61 := Or.inr ⟨base28_61,init28_61⟩
def base28_62 : Nat := baseWord 28 62
theorem init28_62 : initialOK (boxAt 28 62) (cachedGrid 28 62) base28_62 = true ∧
    basicTree 28 62 base28_62 = true := by
  have h : (initialOK (boxAt 28 62) (cachedGrid 28 62) base28_62 &&
      basicTree 28 62 base28_62) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_62 : Prepared 28 62 := Or.inr ⟨base28_62,init28_62⟩
def base28_63 : Nat := baseWord 28 63
theorem init28_63 : initialOK (boxAt 28 63) (cachedGrid 28 63) base28_63 = true ∧
    basicTree 28 63 base28_63 = true := by
  have h : (initialOK (boxAt 28 63) (cachedGrid 28 63) base28_63 &&
      basicTree 28 63 base28_63) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_63 : Prepared 28 63 := Or.inr ⟨base28_63,init28_63⟩

end Stage8Universal.D512
