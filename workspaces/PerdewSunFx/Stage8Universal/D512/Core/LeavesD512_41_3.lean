import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base41_48 : Nat := baseWord 41 48
theorem init41_48 : initialOK (boxAt 41 48) (cachedGrid 41 48) base41_48 = true ∧
    basicTree 41 48 base41_48 = true := by
  have h : (initialOK (boxAt 41 48) (cachedGrid 41 48) base41_48 &&
      basicTree 41 48 base41_48) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_48 : Prepared 41 48 := Or.inr ⟨base41_48,init41_48⟩
def base41_49 : Nat := baseWord 41 49
theorem init41_49 : initialOK (boxAt 41 49) (cachedGrid 41 49) base41_49 = true ∧
    basicTree 41 49 base41_49 = true := by
  have h : (initialOK (boxAt 41 49) (cachedGrid 41 49) base41_49 &&
      basicTree 41 49 base41_49) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_49 : Prepared 41 49 := Or.inr ⟨base41_49,init41_49⟩
def base41_50 : Nat := baseWord 41 50
theorem init41_50 : initialOK (boxAt 41 50) (cachedGrid 41 50) base41_50 = true ∧
    basicTree 41 50 base41_50 = true := by
  have h : (initialOK (boxAt 41 50) (cachedGrid 41 50) base41_50 &&
      basicTree 41 50 base41_50) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_50 : Prepared 41 50 := Or.inr ⟨base41_50,init41_50⟩
def base41_51 : Nat := baseWord 41 51
theorem init41_51 : initialOK (boxAt 41 51) (cachedGrid 41 51) base41_51 = true ∧
    basicTree 41 51 base41_51 = true := by
  have h : (initialOK (boxAt 41 51) (cachedGrid 41 51) base41_51 &&
      basicTree 41 51 base41_51) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_51 : Prepared 41 51 := Or.inr ⟨base41_51,init41_51⟩
def base41_52 : Nat := baseWord 41 52
theorem init41_52 : initialOK (boxAt 41 52) (cachedGrid 41 52) base41_52 = true ∧
    basicTree 41 52 base41_52 = true := by
  have h : (initialOK (boxAt 41 52) (cachedGrid 41 52) base41_52 &&
      basicTree 41 52 base41_52) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_52 : Prepared 41 52 := Or.inr ⟨base41_52,init41_52⟩
def base41_53 : Nat := baseWord 41 53
theorem init41_53 : initialOK (boxAt 41 53) (cachedGrid 41 53) base41_53 = true ∧
    basicTree 41 53 base41_53 = true := by
  have h : (initialOK (boxAt 41 53) (cachedGrid 41 53) base41_53 &&
      basicTree 41 53 base41_53) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_53 : Prepared 41 53 := Or.inr ⟨base41_53,init41_53⟩
def base41_54 : Nat := baseWord 41 54
theorem init41_54 : initialOK (boxAt 41 54) (cachedGrid 41 54) base41_54 = true ∧
    basicTree 41 54 base41_54 = true := by
  have h : (initialOK (boxAt 41 54) (cachedGrid 41 54) base41_54 &&
      basicTree 41 54 base41_54) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_54 : Prepared 41 54 := Or.inr ⟨base41_54,init41_54⟩
def base41_55 : Nat := baseWord 41 55
theorem init41_55 : initialOK (boxAt 41 55) (cachedGrid 41 55) base41_55 = true ∧
    basicTree 41 55 base41_55 = true := by
  have h : (initialOK (boxAt 41 55) (cachedGrid 41 55) base41_55 &&
      basicTree 41 55 base41_55) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_55 : Prepared 41 55 := Or.inr ⟨base41_55,init41_55⟩
def base41_56 : Nat := baseWord 41 56
theorem init41_56 : initialOK (boxAt 41 56) (cachedGrid 41 56) base41_56 = true ∧
    basicTree 41 56 base41_56 = true := by
  have h : (initialOK (boxAt 41 56) (cachedGrid 41 56) base41_56 &&
      basicTree 41 56 base41_56) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_56 : Prepared 41 56 := Or.inr ⟨base41_56,init41_56⟩
def base41_57 : Nat := baseWord 41 57
theorem init41_57 : initialOK (boxAt 41 57) (cachedGrid 41 57) base41_57 = true ∧
    basicTree 41 57 base41_57 = true := by
  have h : (initialOK (boxAt 41 57) (cachedGrid 41 57) base41_57 &&
      basicTree 41 57 base41_57) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_57 : Prepared 41 57 := Or.inr ⟨base41_57,init41_57⟩
def base41_58 : Nat := baseWord 41 58
theorem init41_58 : initialOK (boxAt 41 58) (cachedGrid 41 58) base41_58 = true ∧
    basicTree 41 58 base41_58 = true := by
  have h : (initialOK (boxAt 41 58) (cachedGrid 41 58) base41_58 &&
      basicTree 41 58 base41_58) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_58 : Prepared 41 58 := Or.inr ⟨base41_58,init41_58⟩
def base41_59 : Nat := baseWord 41 59
theorem init41_59 : initialOK (boxAt 41 59) (cachedGrid 41 59) base41_59 = true ∧
    basicTree 41 59 base41_59 = true := by
  have h : (initialOK (boxAt 41 59) (cachedGrid 41 59) base41_59 &&
      basicTree 41 59 base41_59) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_59 : Prepared 41 59 := Or.inr ⟨base41_59,init41_59⟩
def base41_60 : Nat := baseWord 41 60
theorem init41_60 : initialOK (boxAt 41 60) (cachedGrid 41 60) base41_60 = true ∧
    basicTree 41 60 base41_60 = true := by
  have h : (initialOK (boxAt 41 60) (cachedGrid 41 60) base41_60 &&
      basicTree 41 60 base41_60) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_60 : Prepared 41 60 := Or.inr ⟨base41_60,init41_60⟩
def base41_61 : Nat := baseWord 41 61
theorem init41_61 : initialOK (boxAt 41 61) (cachedGrid 41 61) base41_61 = true ∧
    basicTree 41 61 base41_61 = true := by
  have h : (initialOK (boxAt 41 61) (cachedGrid 41 61) base41_61 &&
      basicTree 41 61 base41_61) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_61 : Prepared 41 61 := Or.inr ⟨base41_61,init41_61⟩
def base41_62 : Nat := baseWord 41 62
theorem init41_62 : initialOK (boxAt 41 62) (cachedGrid 41 62) base41_62 = true ∧
    basicTree 41 62 base41_62 = true := by
  have h : (initialOK (boxAt 41 62) (cachedGrid 41 62) base41_62 &&
      basicTree 41 62 base41_62) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_62 : Prepared 41 62 := Or.inr ⟨base41_62,init41_62⟩
def base41_63 : Nat := baseWord 41 63
theorem init41_63 : initialOK (boxAt 41 63) (cachedGrid 41 63) base41_63 = true ∧
    basicTree 41 63 base41_63 = true := by
  have h : (initialOK (boxAt 41 63) (cachedGrid 41 63) base41_63 &&
      basicTree 41 63 base41_63) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_63 : Prepared 41 63 := Or.inr ⟨base41_63,init41_63⟩

end Stage8Universal.D512
