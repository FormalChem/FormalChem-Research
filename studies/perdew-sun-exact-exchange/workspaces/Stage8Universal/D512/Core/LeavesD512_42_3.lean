import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base42_48 : Nat := baseWord 42 48
theorem init42_48 : initialOK (boxAt 42 48) (cachedGrid 42 48) base42_48 = true ∧
    basicTree 42 48 base42_48 = true := by
  have h : (initialOK (boxAt 42 48) (cachedGrid 42 48) base42_48 &&
      basicTree 42 48 base42_48) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_48 : Prepared 42 48 := Or.inr ⟨base42_48,init42_48⟩
def base42_49 : Nat := baseWord 42 49
theorem init42_49 : initialOK (boxAt 42 49) (cachedGrid 42 49) base42_49 = true ∧
    basicTree 42 49 base42_49 = true := by
  have h : (initialOK (boxAt 42 49) (cachedGrid 42 49) base42_49 &&
      basicTree 42 49 base42_49) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_49 : Prepared 42 49 := Or.inr ⟨base42_49,init42_49⟩
def base42_50 : Nat := baseWord 42 50
theorem init42_50 : initialOK (boxAt 42 50) (cachedGrid 42 50) base42_50 = true ∧
    basicTree 42 50 base42_50 = true := by
  have h : (initialOK (boxAt 42 50) (cachedGrid 42 50) base42_50 &&
      basicTree 42 50 base42_50) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_50 : Prepared 42 50 := Or.inr ⟨base42_50,init42_50⟩
def base42_51 : Nat := baseWord 42 51
theorem init42_51 : initialOK (boxAt 42 51) (cachedGrid 42 51) base42_51 = true ∧
    basicTree 42 51 base42_51 = true := by
  have h : (initialOK (boxAt 42 51) (cachedGrid 42 51) base42_51 &&
      basicTree 42 51 base42_51) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_51 : Prepared 42 51 := Or.inr ⟨base42_51,init42_51⟩
def base42_52 : Nat := baseWord 42 52
theorem init42_52 : initialOK (boxAt 42 52) (cachedGrid 42 52) base42_52 = true ∧
    basicTree 42 52 base42_52 = true := by
  have h : (initialOK (boxAt 42 52) (cachedGrid 42 52) base42_52 &&
      basicTree 42 52 base42_52) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_52 : Prepared 42 52 := Or.inr ⟨base42_52,init42_52⟩
def base42_53 : Nat := baseWord 42 53
theorem init42_53 : initialOK (boxAt 42 53) (cachedGrid 42 53) base42_53 = true ∧
    basicTree 42 53 base42_53 = true := by
  have h : (initialOK (boxAt 42 53) (cachedGrid 42 53) base42_53 &&
      basicTree 42 53 base42_53) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_53 : Prepared 42 53 := Or.inr ⟨base42_53,init42_53⟩
def base42_54 : Nat := baseWord 42 54
theorem init42_54 : initialOK (boxAt 42 54) (cachedGrid 42 54) base42_54 = true ∧
    basicTree 42 54 base42_54 = true := by
  have h : (initialOK (boxAt 42 54) (cachedGrid 42 54) base42_54 &&
      basicTree 42 54 base42_54) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_54 : Prepared 42 54 := Or.inr ⟨base42_54,init42_54⟩
def base42_55 : Nat := baseWord 42 55
theorem init42_55 : initialOK (boxAt 42 55) (cachedGrid 42 55) base42_55 = true ∧
    basicTree 42 55 base42_55 = true := by
  have h : (initialOK (boxAt 42 55) (cachedGrid 42 55) base42_55 &&
      basicTree 42 55 base42_55) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_55 : Prepared 42 55 := Or.inr ⟨base42_55,init42_55⟩
def base42_56 : Nat := baseWord 42 56
theorem init42_56 : initialOK (boxAt 42 56) (cachedGrid 42 56) base42_56 = true ∧
    basicTree 42 56 base42_56 = true := by
  have h : (initialOK (boxAt 42 56) (cachedGrid 42 56) base42_56 &&
      basicTree 42 56 base42_56) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_56 : Prepared 42 56 := Or.inr ⟨base42_56,init42_56⟩
def base42_57 : Nat := baseWord 42 57
theorem init42_57 : initialOK (boxAt 42 57) (cachedGrid 42 57) base42_57 = true ∧
    basicTree 42 57 base42_57 = true := by
  have h : (initialOK (boxAt 42 57) (cachedGrid 42 57) base42_57 &&
      basicTree 42 57 base42_57) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_57 : Prepared 42 57 := Or.inr ⟨base42_57,init42_57⟩
def base42_58 : Nat := baseWord 42 58
theorem init42_58 : initialOK (boxAt 42 58) (cachedGrid 42 58) base42_58 = true ∧
    basicTree 42 58 base42_58 = true := by
  have h : (initialOK (boxAt 42 58) (cachedGrid 42 58) base42_58 &&
      basicTree 42 58 base42_58) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_58 : Prepared 42 58 := Or.inr ⟨base42_58,init42_58⟩
def base42_59 : Nat := baseWord 42 59
theorem init42_59 : initialOK (boxAt 42 59) (cachedGrid 42 59) base42_59 = true ∧
    basicTree 42 59 base42_59 = true := by
  have h : (initialOK (boxAt 42 59) (cachedGrid 42 59) base42_59 &&
      basicTree 42 59 base42_59) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_59 : Prepared 42 59 := Or.inr ⟨base42_59,init42_59⟩
def base42_60 : Nat := baseWord 42 60
theorem init42_60 : initialOK (boxAt 42 60) (cachedGrid 42 60) base42_60 = true ∧
    basicTree 42 60 base42_60 = true := by
  have h : (initialOK (boxAt 42 60) (cachedGrid 42 60) base42_60 &&
      basicTree 42 60 base42_60) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_60 : Prepared 42 60 := Or.inr ⟨base42_60,init42_60⟩
def base42_61 : Nat := baseWord 42 61
theorem init42_61 : initialOK (boxAt 42 61) (cachedGrid 42 61) base42_61 = true ∧
    basicTree 42 61 base42_61 = true := by
  have h : (initialOK (boxAt 42 61) (cachedGrid 42 61) base42_61 &&
      basicTree 42 61 base42_61) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_61 : Prepared 42 61 := Or.inr ⟨base42_61,init42_61⟩
def base42_62 : Nat := baseWord 42 62
theorem init42_62 : initialOK (boxAt 42 62) (cachedGrid 42 62) base42_62 = true ∧
    basicTree 42 62 base42_62 = true := by
  have h : (initialOK (boxAt 42 62) (cachedGrid 42 62) base42_62 &&
      basicTree 42 62 base42_62) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_62 : Prepared 42 62 := Or.inr ⟨base42_62,init42_62⟩
def base42_63 : Nat := baseWord 42 63
theorem init42_63 : initialOK (boxAt 42 63) (cachedGrid 42 63) base42_63 = true ∧
    basicTree 42 63 base42_63 = true := by
  have h : (initialOK (boxAt 42 63) (cachedGrid 42 63) base42_63 &&
      basicTree 42 63 base42_63) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_63 : Prepared 42 63 := Or.inr ⟨base42_63,init42_63⟩

end Stage8Universal.D512
