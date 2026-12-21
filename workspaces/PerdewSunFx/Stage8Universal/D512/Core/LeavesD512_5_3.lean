import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_48 : Nat := baseWord 5 48
theorem init5_48 : initialOK (boxAt 5 48) (cachedGrid 5 48) base5_48 = true ∧
    basicTree 5 48 base5_48 = true := by
  have h : (initialOK (boxAt 5 48) (cachedGrid 5 48) base5_48 &&
      basicTree 5 48 base5_48) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_48 : Prepared 5 48 := Or.inr ⟨base5_48,init5_48⟩
def base5_49 : Nat := baseWord 5 49
theorem init5_49 : initialOK (boxAt 5 49) (cachedGrid 5 49) base5_49 = true ∧
    basicTree 5 49 base5_49 = true := by
  have h : (initialOK (boxAt 5 49) (cachedGrid 5 49) base5_49 &&
      basicTree 5 49 base5_49) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_49 : Prepared 5 49 := Or.inr ⟨base5_49,init5_49⟩
def base5_50 : Nat := baseWord 5 50
theorem init5_50 : initialOK (boxAt 5 50) (cachedGrid 5 50) base5_50 = true ∧
    basicTree 5 50 base5_50 = true := by
  have h : (initialOK (boxAt 5 50) (cachedGrid 5 50) base5_50 &&
      basicTree 5 50 base5_50) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_50 : Prepared 5 50 := Or.inr ⟨base5_50,init5_50⟩
def base5_51 : Nat := baseWord 5 51
theorem init5_51 : initialOK (boxAt 5 51) (cachedGrid 5 51) base5_51 = true ∧
    basicTree 5 51 base5_51 = true := by
  have h : (initialOK (boxAt 5 51) (cachedGrid 5 51) base5_51 &&
      basicTree 5 51 base5_51) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_51 : Prepared 5 51 := Or.inr ⟨base5_51,init5_51⟩
def base5_52 : Nat := baseWord 5 52
theorem init5_52 : initialOK (boxAt 5 52) (cachedGrid 5 52) base5_52 = true ∧
    basicTree 5 52 base5_52 = true := by
  have h : (initialOK (boxAt 5 52) (cachedGrid 5 52) base5_52 &&
      basicTree 5 52 base5_52) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_52 : Prepared 5 52 := Or.inr ⟨base5_52,init5_52⟩
def base5_53 : Nat := baseWord 5 53
theorem init5_53 : initialOK (boxAt 5 53) (cachedGrid 5 53) base5_53 = true ∧
    basicTree 5 53 base5_53 = true := by
  have h : (initialOK (boxAt 5 53) (cachedGrid 5 53) base5_53 &&
      basicTree 5 53 base5_53) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_53 : Prepared 5 53 := Or.inr ⟨base5_53,init5_53⟩
def base5_54 : Nat := baseWord 5 54
theorem init5_54 : initialOK (boxAt 5 54) (cachedGrid 5 54) base5_54 = true ∧
    basicTree 5 54 base5_54 = true := by
  have h : (initialOK (boxAt 5 54) (cachedGrid 5 54) base5_54 &&
      basicTree 5 54 base5_54) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_54 : Prepared 5 54 := Or.inr ⟨base5_54,init5_54⟩
def base5_55 : Nat := baseWord 5 55
theorem init5_55 : initialOK (boxAt 5 55) (cachedGrid 5 55) base5_55 = true ∧
    basicTree 5 55 base5_55 = true := by
  have h : (initialOK (boxAt 5 55) (cachedGrid 5 55) base5_55 &&
      basicTree 5 55 base5_55) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_55 : Prepared 5 55 := Or.inr ⟨base5_55,init5_55⟩
def base5_56 : Nat := baseWord 5 56
theorem init5_56 : initialOK (boxAt 5 56) (cachedGrid 5 56) base5_56 = true ∧
    basicTree 5 56 base5_56 = true := by
  have h : (initialOK (boxAt 5 56) (cachedGrid 5 56) base5_56 &&
      basicTree 5 56 base5_56) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_56 : Prepared 5 56 := Or.inr ⟨base5_56,init5_56⟩
def base5_57 : Nat := baseWord 5 57
theorem init5_57 : initialOK (boxAt 5 57) (cachedGrid 5 57) base5_57 = true ∧
    basicTree 5 57 base5_57 = true := by
  have h : (initialOK (boxAt 5 57) (cachedGrid 5 57) base5_57 &&
      basicTree 5 57 base5_57) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_57 : Prepared 5 57 := Or.inr ⟨base5_57,init5_57⟩
def base5_58 : Nat := baseWord 5 58
theorem init5_58 : initialOK (boxAt 5 58) (cachedGrid 5 58) base5_58 = true ∧
    basicTree 5 58 base5_58 = true := by
  have h : (initialOK (boxAt 5 58) (cachedGrid 5 58) base5_58 &&
      basicTree 5 58 base5_58) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_58 : Prepared 5 58 := Or.inr ⟨base5_58,init5_58⟩
def base5_59 : Nat := baseWord 5 59
theorem init5_59 : initialOK (boxAt 5 59) (cachedGrid 5 59) base5_59 = true ∧
    basicTree 5 59 base5_59 = true := by
  have h : (initialOK (boxAt 5 59) (cachedGrid 5 59) base5_59 &&
      basicTree 5 59 base5_59) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_59 : Prepared 5 59 := Or.inr ⟨base5_59,init5_59⟩
def base5_60 : Nat := baseWord 5 60
theorem init5_60 : initialOK (boxAt 5 60) (cachedGrid 5 60) base5_60 = true ∧
    basicTree 5 60 base5_60 = true := by
  have h : (initialOK (boxAt 5 60) (cachedGrid 5 60) base5_60 &&
      basicTree 5 60 base5_60) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_60 : Prepared 5 60 := Or.inr ⟨base5_60,init5_60⟩
def base5_61 : Nat := baseWord 5 61
theorem init5_61 : initialOK (boxAt 5 61) (cachedGrid 5 61) base5_61 = true ∧
    basicTree 5 61 base5_61 = true := by
  have h : (initialOK (boxAt 5 61) (cachedGrid 5 61) base5_61 &&
      basicTree 5 61 base5_61) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_61 : Prepared 5 61 := Or.inr ⟨base5_61,init5_61⟩
def base5_62 : Nat := baseWord 5 62
theorem init5_62 : initialOK (boxAt 5 62) (cachedGrid 5 62) base5_62 = true ∧
    basicTree 5 62 base5_62 = true := by
  have h : (initialOK (boxAt 5 62) (cachedGrid 5 62) base5_62 &&
      basicTree 5 62 base5_62) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_62 : Prepared 5 62 := Or.inr ⟨base5_62,init5_62⟩
def base5_63 : Nat := baseWord 5 63
theorem init5_63 : initialOK (boxAt 5 63) (cachedGrid 5 63) base5_63 = true ∧
    basicTree 5 63 base5_63 = true := by
  have h : (initialOK (boxAt 5 63) (cachedGrid 5 63) base5_63 &&
      basicTree 5 63 base5_63) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_63 : Prepared 5 63 := Or.inr ⟨base5_63,init5_63⟩

end Stage8Universal.D512
