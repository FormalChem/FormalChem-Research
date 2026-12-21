import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base15_48 : Nat := baseWord 15 48
theorem init15_48 : initialOK (boxAt 15 48) (cachedGrid 15 48) base15_48 = true ∧
    basicTree 15 48 base15_48 = true := by
  have h : (initialOK (boxAt 15 48) (cachedGrid 15 48) base15_48 &&
      basicTree 15 48 base15_48) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_48 : Prepared 15 48 := Or.inr ⟨base15_48,init15_48⟩
def base15_49 : Nat := baseWord 15 49
theorem init15_49 : initialOK (boxAt 15 49) (cachedGrid 15 49) base15_49 = true ∧
    basicTree 15 49 base15_49 = true := by
  have h : (initialOK (boxAt 15 49) (cachedGrid 15 49) base15_49 &&
      basicTree 15 49 base15_49) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_49 : Prepared 15 49 := Or.inr ⟨base15_49,init15_49⟩
def base15_50 : Nat := baseWord 15 50
theorem init15_50 : initialOK (boxAt 15 50) (cachedGrid 15 50) base15_50 = true ∧
    basicTree 15 50 base15_50 = true := by
  have h : (initialOK (boxAt 15 50) (cachedGrid 15 50) base15_50 &&
      basicTree 15 50 base15_50) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_50 : Prepared 15 50 := Or.inr ⟨base15_50,init15_50⟩
def base15_51 : Nat := baseWord 15 51
theorem init15_51 : initialOK (boxAt 15 51) (cachedGrid 15 51) base15_51 = true ∧
    basicTree 15 51 base15_51 = true := by
  have h : (initialOK (boxAt 15 51) (cachedGrid 15 51) base15_51 &&
      basicTree 15 51 base15_51) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_51 : Prepared 15 51 := Or.inr ⟨base15_51,init15_51⟩
def base15_52 : Nat := baseWord 15 52
theorem init15_52 : initialOK (boxAt 15 52) (cachedGrid 15 52) base15_52 = true ∧
    basicTree 15 52 base15_52 = true := by
  have h : (initialOK (boxAt 15 52) (cachedGrid 15 52) base15_52 &&
      basicTree 15 52 base15_52) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_52 : Prepared 15 52 := Or.inr ⟨base15_52,init15_52⟩
def base15_53 : Nat := baseWord 15 53
theorem init15_53 : initialOK (boxAt 15 53) (cachedGrid 15 53) base15_53 = true ∧
    basicTree 15 53 base15_53 = true := by
  have h : (initialOK (boxAt 15 53) (cachedGrid 15 53) base15_53 &&
      basicTree 15 53 base15_53) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_53 : Prepared 15 53 := Or.inr ⟨base15_53,init15_53⟩
def base15_54 : Nat := baseWord 15 54
theorem init15_54 : initialOK (boxAt 15 54) (cachedGrid 15 54) base15_54 = true ∧
    basicTree 15 54 base15_54 = true := by
  have h : (initialOK (boxAt 15 54) (cachedGrid 15 54) base15_54 &&
      basicTree 15 54 base15_54) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_54 : Prepared 15 54 := Or.inr ⟨base15_54,init15_54⟩
def base15_55 : Nat := baseWord 15 55
theorem init15_55 : initialOK (boxAt 15 55) (cachedGrid 15 55) base15_55 = true ∧
    basicTree 15 55 base15_55 = true := by
  have h : (initialOK (boxAt 15 55) (cachedGrid 15 55) base15_55 &&
      basicTree 15 55 base15_55) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_55 : Prepared 15 55 := Or.inr ⟨base15_55,init15_55⟩
def base15_56 : Nat := baseWord 15 56
theorem init15_56 : initialOK (boxAt 15 56) (cachedGrid 15 56) base15_56 = true ∧
    basicTree 15 56 base15_56 = true := by
  have h : (initialOK (boxAt 15 56) (cachedGrid 15 56) base15_56 &&
      basicTree 15 56 base15_56) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_56 : Prepared 15 56 := Or.inr ⟨base15_56,init15_56⟩
def base15_57 : Nat := baseWord 15 57
theorem init15_57 : initialOK (boxAt 15 57) (cachedGrid 15 57) base15_57 = true ∧
    basicTree 15 57 base15_57 = true := by
  have h : (initialOK (boxAt 15 57) (cachedGrid 15 57) base15_57 &&
      basicTree 15 57 base15_57) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_57 : Prepared 15 57 := Or.inr ⟨base15_57,init15_57⟩
def base15_58 : Nat := baseWord 15 58
theorem init15_58 : initialOK (boxAt 15 58) (cachedGrid 15 58) base15_58 = true ∧
    basicTree 15 58 base15_58 = true := by
  have h : (initialOK (boxAt 15 58) (cachedGrid 15 58) base15_58 &&
      basicTree 15 58 base15_58) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_58 : Prepared 15 58 := Or.inr ⟨base15_58,init15_58⟩
def base15_59 : Nat := baseWord 15 59
theorem init15_59 : initialOK (boxAt 15 59) (cachedGrid 15 59) base15_59 = true ∧
    basicTree 15 59 base15_59 = true := by
  have h : (initialOK (boxAt 15 59) (cachedGrid 15 59) base15_59 &&
      basicTree 15 59 base15_59) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_59 : Prepared 15 59 := Or.inr ⟨base15_59,init15_59⟩
def base15_60 : Nat := baseWord 15 60
theorem init15_60 : initialOK (boxAt 15 60) (cachedGrid 15 60) base15_60 = true ∧
    basicTree 15 60 base15_60 = true := by
  have h : (initialOK (boxAt 15 60) (cachedGrid 15 60) base15_60 &&
      basicTree 15 60 base15_60) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_60 : Prepared 15 60 := Or.inr ⟨base15_60,init15_60⟩
def base15_61 : Nat := baseWord 15 61
theorem init15_61 : initialOK (boxAt 15 61) (cachedGrid 15 61) base15_61 = true ∧
    basicTree 15 61 base15_61 = true := by
  have h : (initialOK (boxAt 15 61) (cachedGrid 15 61) base15_61 &&
      basicTree 15 61 base15_61) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_61 : Prepared 15 61 := Or.inr ⟨base15_61,init15_61⟩
def base15_62 : Nat := baseWord 15 62
theorem init15_62 : initialOK (boxAt 15 62) (cachedGrid 15 62) base15_62 = true ∧
    basicTree 15 62 base15_62 = true := by
  have h : (initialOK (boxAt 15 62) (cachedGrid 15 62) base15_62 &&
      basicTree 15 62 base15_62) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_62 : Prepared 15 62 := Or.inr ⟨base15_62,init15_62⟩
def base15_63 : Nat := baseWord 15 63
theorem init15_63 : initialOK (boxAt 15 63) (cachedGrid 15 63) base15_63 = true ∧
    basicTree 15 63 base15_63 = true := by
  have h : (initialOK (boxAt 15 63) (cachedGrid 15 63) base15_63 &&
      basicTree 15 63 base15_63) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_63 : Prepared 15 63 := Or.inr ⟨base15_63,init15_63⟩

end Stage8Universal.D512
