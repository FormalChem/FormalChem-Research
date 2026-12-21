import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base55_48 : Nat := baseWord 55 48
theorem init55_48 : initialOK (boxAt 55 48) (cachedGrid 55 48) base55_48 = true ∧
    basicTree 55 48 base55_48 = true := by
  have h : (initialOK (boxAt 55 48) (cachedGrid 55 48) base55_48 &&
      basicTree 55 48 base55_48) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_48 : Prepared 55 48 := Or.inr ⟨base55_48,init55_48⟩
def base55_49 : Nat := baseWord 55 49
theorem init55_49 : initialOK (boxAt 55 49) (cachedGrid 55 49) base55_49 = true ∧
    basicTree 55 49 base55_49 = true := by
  have h : (initialOK (boxAt 55 49) (cachedGrid 55 49) base55_49 &&
      basicTree 55 49 base55_49) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_49 : Prepared 55 49 := Or.inr ⟨base55_49,init55_49⟩
def base55_50 : Nat := baseWord 55 50
theorem init55_50 : initialOK (boxAt 55 50) (cachedGrid 55 50) base55_50 = true ∧
    basicTree 55 50 base55_50 = true := by
  have h : (initialOK (boxAt 55 50) (cachedGrid 55 50) base55_50 &&
      basicTree 55 50 base55_50) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_50 : Prepared 55 50 := Or.inr ⟨base55_50,init55_50⟩
def base55_51 : Nat := baseWord 55 51
theorem init55_51 : initialOK (boxAt 55 51) (cachedGrid 55 51) base55_51 = true ∧
    basicTree 55 51 base55_51 = true := by
  have h : (initialOK (boxAt 55 51) (cachedGrid 55 51) base55_51 &&
      basicTree 55 51 base55_51) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_51 : Prepared 55 51 := Or.inr ⟨base55_51,init55_51⟩
def base55_52 : Nat := baseWord 55 52
theorem init55_52 : initialOK (boxAt 55 52) (cachedGrid 55 52) base55_52 = true ∧
    basicTree 55 52 base55_52 = true := by
  have h : (initialOK (boxAt 55 52) (cachedGrid 55 52) base55_52 &&
      basicTree 55 52 base55_52) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_52 : Prepared 55 52 := Or.inr ⟨base55_52,init55_52⟩
def base55_53 : Nat := baseWord 55 53
theorem init55_53 : initialOK (boxAt 55 53) (cachedGrid 55 53) base55_53 = true ∧
    basicTree 55 53 base55_53 = true := by
  have h : (initialOK (boxAt 55 53) (cachedGrid 55 53) base55_53 &&
      basicTree 55 53 base55_53) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_53 : Prepared 55 53 := Or.inr ⟨base55_53,init55_53⟩
def base55_54 : Nat := baseWord 55 54
theorem init55_54 : initialOK (boxAt 55 54) (cachedGrid 55 54) base55_54 = true ∧
    basicTree 55 54 base55_54 = true := by
  have h : (initialOK (boxAt 55 54) (cachedGrid 55 54) base55_54 &&
      basicTree 55 54 base55_54) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_54 : Prepared 55 54 := Or.inr ⟨base55_54,init55_54⟩
def base55_55 : Nat := baseWord 55 55
theorem init55_55 : initialOK (boxAt 55 55) (cachedGrid 55 55) base55_55 = true ∧
    basicTree 55 55 base55_55 = true := by
  have h : (initialOK (boxAt 55 55) (cachedGrid 55 55) base55_55 &&
      basicTree 55 55 base55_55) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_55 : Prepared 55 55 := Or.inr ⟨base55_55,init55_55⟩
def base55_56 : Nat := baseWord 55 56
theorem init55_56 : initialOK (boxAt 55 56) (cachedGrid 55 56) base55_56 = true ∧
    basicTree 55 56 base55_56 = true := by
  have h : (initialOK (boxAt 55 56) (cachedGrid 55 56) base55_56 &&
      basicTree 55 56 base55_56) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_56 : Prepared 55 56 := Or.inr ⟨base55_56,init55_56⟩
def base55_57 : Nat := baseWord 55 57
theorem init55_57 : initialOK (boxAt 55 57) (cachedGrid 55 57) base55_57 = true ∧
    basicTree 55 57 base55_57 = true := by
  have h : (initialOK (boxAt 55 57) (cachedGrid 55 57) base55_57 &&
      basicTree 55 57 base55_57) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_57 : Prepared 55 57 := Or.inr ⟨base55_57,init55_57⟩
def base55_58 : Nat := baseWord 55 58
theorem init55_58 : initialOK (boxAt 55 58) (cachedGrid 55 58) base55_58 = true ∧
    basicTree 55 58 base55_58 = true := by
  have h : (initialOK (boxAt 55 58) (cachedGrid 55 58) base55_58 &&
      basicTree 55 58 base55_58) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_58 : Prepared 55 58 := Or.inr ⟨base55_58,init55_58⟩
def base55_59 : Nat := baseWord 55 59
theorem init55_59 : initialOK (boxAt 55 59) (cachedGrid 55 59) base55_59 = true ∧
    basicTree 55 59 base55_59 = true := by
  have h : (initialOK (boxAt 55 59) (cachedGrid 55 59) base55_59 &&
      basicTree 55 59 base55_59) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_59 : Prepared 55 59 := Or.inr ⟨base55_59,init55_59⟩
def base55_60 : Nat := baseWord 55 60
theorem init55_60 : initialOK (boxAt 55 60) (cachedGrid 55 60) base55_60 = true ∧
    basicTree 55 60 base55_60 = true := by
  have h : (initialOK (boxAt 55 60) (cachedGrid 55 60) base55_60 &&
      basicTree 55 60 base55_60) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_60 : Prepared 55 60 := Or.inr ⟨base55_60,init55_60⟩
def base55_61 : Nat := baseWord 55 61
theorem init55_61 : initialOK (boxAt 55 61) (cachedGrid 55 61) base55_61 = true ∧
    basicTree 55 61 base55_61 = true := by
  have h : (initialOK (boxAt 55 61) (cachedGrid 55 61) base55_61 &&
      basicTree 55 61 base55_61) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_61 : Prepared 55 61 := Or.inr ⟨base55_61,init55_61⟩
def base55_62 : Nat := baseWord 55 62
theorem init55_62 : initialOK (boxAt 55 62) (cachedGrid 55 62) base55_62 = true ∧
    basicTree 55 62 base55_62 = true := by
  have h : (initialOK (boxAt 55 62) (cachedGrid 55 62) base55_62 &&
      basicTree 55 62 base55_62) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_62 : Prepared 55 62 := Or.inr ⟨base55_62,init55_62⟩
def base55_63 : Nat := baseWord 55 63
theorem init55_63 : initialOK (boxAt 55 63) (cachedGrid 55 63) base55_63 = true ∧
    basicTree 55 63 base55_63 = true := by
  have h : (initialOK (boxAt 55 63) (cachedGrid 55 63) base55_63 &&
      basicTree 55 63 base55_63) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_63 : Prepared 55 63 := Or.inr ⟨base55_63,init55_63⟩

end Stage8Universal.D512
