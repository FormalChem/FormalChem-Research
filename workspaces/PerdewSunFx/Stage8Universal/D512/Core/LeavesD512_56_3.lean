import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base56_48 : Nat := baseWord 56 48
theorem init56_48 : initialOK (boxAt 56 48) (cachedGrid 56 48) base56_48 = true ∧
    basicTree 56 48 base56_48 = true := by
  have h : (initialOK (boxAt 56 48) (cachedGrid 56 48) base56_48 &&
      basicTree 56 48 base56_48) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_48 : Prepared 56 48 := Or.inr ⟨base56_48,init56_48⟩
def base56_49 : Nat := baseWord 56 49
theorem init56_49 : initialOK (boxAt 56 49) (cachedGrid 56 49) base56_49 = true ∧
    basicTree 56 49 base56_49 = true := by
  have h : (initialOK (boxAt 56 49) (cachedGrid 56 49) base56_49 &&
      basicTree 56 49 base56_49) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_49 : Prepared 56 49 := Or.inr ⟨base56_49,init56_49⟩
def base56_50 : Nat := baseWord 56 50
theorem init56_50 : initialOK (boxAt 56 50) (cachedGrid 56 50) base56_50 = true ∧
    basicTree 56 50 base56_50 = true := by
  have h : (initialOK (boxAt 56 50) (cachedGrid 56 50) base56_50 &&
      basicTree 56 50 base56_50) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_50 : Prepared 56 50 := Or.inr ⟨base56_50,init56_50⟩
def base56_51 : Nat := baseWord 56 51
theorem init56_51 : initialOK (boxAt 56 51) (cachedGrid 56 51) base56_51 = true ∧
    basicTree 56 51 base56_51 = true := by
  have h : (initialOK (boxAt 56 51) (cachedGrid 56 51) base56_51 &&
      basicTree 56 51 base56_51) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_51 : Prepared 56 51 := Or.inr ⟨base56_51,init56_51⟩
def base56_52 : Nat := baseWord 56 52
theorem init56_52 : initialOK (boxAt 56 52) (cachedGrid 56 52) base56_52 = true ∧
    basicTree 56 52 base56_52 = true := by
  have h : (initialOK (boxAt 56 52) (cachedGrid 56 52) base56_52 &&
      basicTree 56 52 base56_52) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_52 : Prepared 56 52 := Or.inr ⟨base56_52,init56_52⟩
def base56_53 : Nat := baseWord 56 53
theorem init56_53 : initialOK (boxAt 56 53) (cachedGrid 56 53) base56_53 = true ∧
    basicTree 56 53 base56_53 = true := by
  have h : (initialOK (boxAt 56 53) (cachedGrid 56 53) base56_53 &&
      basicTree 56 53 base56_53) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_53 : Prepared 56 53 := Or.inr ⟨base56_53,init56_53⟩
def base56_54 : Nat := baseWord 56 54
theorem init56_54 : initialOK (boxAt 56 54) (cachedGrid 56 54) base56_54 = true ∧
    basicTree 56 54 base56_54 = true := by
  have h : (initialOK (boxAt 56 54) (cachedGrid 56 54) base56_54 &&
      basicTree 56 54 base56_54) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_54 : Prepared 56 54 := Or.inr ⟨base56_54,init56_54⟩
def base56_55 : Nat := baseWord 56 55
theorem init56_55 : initialOK (boxAt 56 55) (cachedGrid 56 55) base56_55 = true ∧
    basicTree 56 55 base56_55 = true := by
  have h : (initialOK (boxAt 56 55) (cachedGrid 56 55) base56_55 &&
      basicTree 56 55 base56_55) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_55 : Prepared 56 55 := Or.inr ⟨base56_55,init56_55⟩
def base56_56 : Nat := baseWord 56 56
theorem init56_56 : initialOK (boxAt 56 56) (cachedGrid 56 56) base56_56 = true ∧
    basicTree 56 56 base56_56 = true := by
  have h : (initialOK (boxAt 56 56) (cachedGrid 56 56) base56_56 &&
      basicTree 56 56 base56_56) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_56 : Prepared 56 56 := Or.inr ⟨base56_56,init56_56⟩
def base56_57 : Nat := baseWord 56 57
theorem init56_57 : initialOK (boxAt 56 57) (cachedGrid 56 57) base56_57 = true ∧
    basicTree 56 57 base56_57 = true := by
  have h : (initialOK (boxAt 56 57) (cachedGrid 56 57) base56_57 &&
      basicTree 56 57 base56_57) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_57 : Prepared 56 57 := Or.inr ⟨base56_57,init56_57⟩
def base56_58 : Nat := baseWord 56 58
theorem init56_58 : initialOK (boxAt 56 58) (cachedGrid 56 58) base56_58 = true ∧
    basicTree 56 58 base56_58 = true := by
  have h : (initialOK (boxAt 56 58) (cachedGrid 56 58) base56_58 &&
      basicTree 56 58 base56_58) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_58 : Prepared 56 58 := Or.inr ⟨base56_58,init56_58⟩
def base56_59 : Nat := baseWord 56 59
theorem init56_59 : initialOK (boxAt 56 59) (cachedGrid 56 59) base56_59 = true ∧
    basicTree 56 59 base56_59 = true := by
  have h : (initialOK (boxAt 56 59) (cachedGrid 56 59) base56_59 &&
      basicTree 56 59 base56_59) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_59 : Prepared 56 59 := Or.inr ⟨base56_59,init56_59⟩
def base56_60 : Nat := baseWord 56 60
theorem init56_60 : initialOK (boxAt 56 60) (cachedGrid 56 60) base56_60 = true ∧
    basicTree 56 60 base56_60 = true := by
  have h : (initialOK (boxAt 56 60) (cachedGrid 56 60) base56_60 &&
      basicTree 56 60 base56_60) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_60 : Prepared 56 60 := Or.inr ⟨base56_60,init56_60⟩
def base56_61 : Nat := baseWord 56 61
theorem init56_61 : initialOK (boxAt 56 61) (cachedGrid 56 61) base56_61 = true ∧
    basicTree 56 61 base56_61 = true := by
  have h : (initialOK (boxAt 56 61) (cachedGrid 56 61) base56_61 &&
      basicTree 56 61 base56_61) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_61 : Prepared 56 61 := Or.inr ⟨base56_61,init56_61⟩
def base56_62 : Nat := baseWord 56 62
theorem init56_62 : initialOK (boxAt 56 62) (cachedGrid 56 62) base56_62 = true ∧
    basicTree 56 62 base56_62 = true := by
  have h : (initialOK (boxAt 56 62) (cachedGrid 56 62) base56_62 &&
      basicTree 56 62 base56_62) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_62 : Prepared 56 62 := Or.inr ⟨base56_62,init56_62⟩
def base56_63 : Nat := baseWord 56 63
theorem init56_63 : initialOK (boxAt 56 63) (cachedGrid 56 63) base56_63 = true ∧
    basicTree 56 63 base56_63 = true := by
  have h : (initialOK (boxAt 56 63) (cachedGrid 56 63) base56_63 &&
      basicTree 56 63 base56_63) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_63 : Prepared 56 63 := Or.inr ⟨base56_63,init56_63⟩

end Stage8Universal.D512
