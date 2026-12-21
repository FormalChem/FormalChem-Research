import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base46_48 : Nat := baseWord 46 48
theorem init46_48 : initialOK (boxAt 46 48) (cachedGrid 46 48) base46_48 = true ∧
    basicTree 46 48 base46_48 = true := by
  have h : (initialOK (boxAt 46 48) (cachedGrid 46 48) base46_48 &&
      basicTree 46 48 base46_48) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_48 : Prepared 46 48 := Or.inr ⟨base46_48,init46_48⟩
def base46_49 : Nat := baseWord 46 49
theorem init46_49 : initialOK (boxAt 46 49) (cachedGrid 46 49) base46_49 = true ∧
    basicTree 46 49 base46_49 = true := by
  have h : (initialOK (boxAt 46 49) (cachedGrid 46 49) base46_49 &&
      basicTree 46 49 base46_49) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_49 : Prepared 46 49 := Or.inr ⟨base46_49,init46_49⟩
def base46_50 : Nat := baseWord 46 50
theorem init46_50 : initialOK (boxAt 46 50) (cachedGrid 46 50) base46_50 = true ∧
    basicTree 46 50 base46_50 = true := by
  have h : (initialOK (boxAt 46 50) (cachedGrid 46 50) base46_50 &&
      basicTree 46 50 base46_50) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_50 : Prepared 46 50 := Or.inr ⟨base46_50,init46_50⟩
def base46_51 : Nat := baseWord 46 51
theorem init46_51 : initialOK (boxAt 46 51) (cachedGrid 46 51) base46_51 = true ∧
    basicTree 46 51 base46_51 = true := by
  have h : (initialOK (boxAt 46 51) (cachedGrid 46 51) base46_51 &&
      basicTree 46 51 base46_51) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_51 : Prepared 46 51 := Or.inr ⟨base46_51,init46_51⟩
def base46_52 : Nat := baseWord 46 52
theorem init46_52 : initialOK (boxAt 46 52) (cachedGrid 46 52) base46_52 = true ∧
    basicTree 46 52 base46_52 = true := by
  have h : (initialOK (boxAt 46 52) (cachedGrid 46 52) base46_52 &&
      basicTree 46 52 base46_52) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_52 : Prepared 46 52 := Or.inr ⟨base46_52,init46_52⟩
def base46_53 : Nat := baseWord 46 53
theorem init46_53 : initialOK (boxAt 46 53) (cachedGrid 46 53) base46_53 = true ∧
    basicTree 46 53 base46_53 = true := by
  have h : (initialOK (boxAt 46 53) (cachedGrid 46 53) base46_53 &&
      basicTree 46 53 base46_53) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_53 : Prepared 46 53 := Or.inr ⟨base46_53,init46_53⟩
def base46_54 : Nat := baseWord 46 54
theorem init46_54 : initialOK (boxAt 46 54) (cachedGrid 46 54) base46_54 = true ∧
    basicTree 46 54 base46_54 = true := by
  have h : (initialOK (boxAt 46 54) (cachedGrid 46 54) base46_54 &&
      basicTree 46 54 base46_54) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_54 : Prepared 46 54 := Or.inr ⟨base46_54,init46_54⟩
def base46_55 : Nat := baseWord 46 55
theorem init46_55 : initialOK (boxAt 46 55) (cachedGrid 46 55) base46_55 = true ∧
    basicTree 46 55 base46_55 = true := by
  have h : (initialOK (boxAt 46 55) (cachedGrid 46 55) base46_55 &&
      basicTree 46 55 base46_55) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_55 : Prepared 46 55 := Or.inr ⟨base46_55,init46_55⟩
def base46_56 : Nat := baseWord 46 56
theorem init46_56 : initialOK (boxAt 46 56) (cachedGrid 46 56) base46_56 = true ∧
    basicTree 46 56 base46_56 = true := by
  have h : (initialOK (boxAt 46 56) (cachedGrid 46 56) base46_56 &&
      basicTree 46 56 base46_56) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_56 : Prepared 46 56 := Or.inr ⟨base46_56,init46_56⟩
def base46_57 : Nat := baseWord 46 57
theorem init46_57 : initialOK (boxAt 46 57) (cachedGrid 46 57) base46_57 = true ∧
    basicTree 46 57 base46_57 = true := by
  have h : (initialOK (boxAt 46 57) (cachedGrid 46 57) base46_57 &&
      basicTree 46 57 base46_57) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_57 : Prepared 46 57 := Or.inr ⟨base46_57,init46_57⟩
def base46_58 : Nat := baseWord 46 58
theorem init46_58 : initialOK (boxAt 46 58) (cachedGrid 46 58) base46_58 = true ∧
    basicTree 46 58 base46_58 = true := by
  have h : (initialOK (boxAt 46 58) (cachedGrid 46 58) base46_58 &&
      basicTree 46 58 base46_58) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_58 : Prepared 46 58 := Or.inr ⟨base46_58,init46_58⟩
def base46_59 : Nat := baseWord 46 59
theorem init46_59 : initialOK (boxAt 46 59) (cachedGrid 46 59) base46_59 = true ∧
    basicTree 46 59 base46_59 = true := by
  have h : (initialOK (boxAt 46 59) (cachedGrid 46 59) base46_59 &&
      basicTree 46 59 base46_59) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_59 : Prepared 46 59 := Or.inr ⟨base46_59,init46_59⟩
def base46_60 : Nat := baseWord 46 60
theorem init46_60 : initialOK (boxAt 46 60) (cachedGrid 46 60) base46_60 = true ∧
    basicTree 46 60 base46_60 = true := by
  have h : (initialOK (boxAt 46 60) (cachedGrid 46 60) base46_60 &&
      basicTree 46 60 base46_60) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_60 : Prepared 46 60 := Or.inr ⟨base46_60,init46_60⟩
def base46_61 : Nat := baseWord 46 61
theorem init46_61 : initialOK (boxAt 46 61) (cachedGrid 46 61) base46_61 = true ∧
    basicTree 46 61 base46_61 = true := by
  have h : (initialOK (boxAt 46 61) (cachedGrid 46 61) base46_61 &&
      basicTree 46 61 base46_61) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_61 : Prepared 46 61 := Or.inr ⟨base46_61,init46_61⟩
def base46_62 : Nat := baseWord 46 62
theorem init46_62 : initialOK (boxAt 46 62) (cachedGrid 46 62) base46_62 = true ∧
    basicTree 46 62 base46_62 = true := by
  have h : (initialOK (boxAt 46 62) (cachedGrid 46 62) base46_62 &&
      basicTree 46 62 base46_62) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_62 : Prepared 46 62 := Or.inr ⟨base46_62,init46_62⟩
def base46_63 : Nat := baseWord 46 63
theorem init46_63 : initialOK (boxAt 46 63) (cachedGrid 46 63) base46_63 = true ∧
    basicTree 46 63 base46_63 = true := by
  have h : (initialOK (boxAt 46 63) (cachedGrid 46 63) base46_63 &&
      basicTree 46 63 base46_63) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_63 : Prepared 46 63 := Or.inr ⟨base46_63,init46_63⟩

end Stage8Universal.D512
