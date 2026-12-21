import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base26_48 : Nat := baseWord 26 48
theorem init26_48 : initialOK (boxAt 26 48) (cachedGrid 26 48) base26_48 = true ∧
    basicTree 26 48 base26_48 = true := by
  have h : (initialOK (boxAt 26 48) (cachedGrid 26 48) base26_48 &&
      basicTree 26 48 base26_48) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_48 : Prepared 26 48 := Or.inr ⟨base26_48,init26_48⟩
def base26_49 : Nat := baseWord 26 49
theorem init26_49 : initialOK (boxAt 26 49) (cachedGrid 26 49) base26_49 = true ∧
    basicTree 26 49 base26_49 = true := by
  have h : (initialOK (boxAt 26 49) (cachedGrid 26 49) base26_49 &&
      basicTree 26 49 base26_49) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_49 : Prepared 26 49 := Or.inr ⟨base26_49,init26_49⟩
def base26_50 : Nat := baseWord 26 50
theorem init26_50 : initialOK (boxAt 26 50) (cachedGrid 26 50) base26_50 = true ∧
    basicTree 26 50 base26_50 = true := by
  have h : (initialOK (boxAt 26 50) (cachedGrid 26 50) base26_50 &&
      basicTree 26 50 base26_50) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_50 : Prepared 26 50 := Or.inr ⟨base26_50,init26_50⟩
def base26_51 : Nat := baseWord 26 51
theorem init26_51 : initialOK (boxAt 26 51) (cachedGrid 26 51) base26_51 = true ∧
    basicTree 26 51 base26_51 = true := by
  have h : (initialOK (boxAt 26 51) (cachedGrid 26 51) base26_51 &&
      basicTree 26 51 base26_51) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_51 : Prepared 26 51 := Or.inr ⟨base26_51,init26_51⟩
def base26_52 : Nat := baseWord 26 52
theorem init26_52 : initialOK (boxAt 26 52) (cachedGrid 26 52) base26_52 = true ∧
    basicTree 26 52 base26_52 = true := by
  have h : (initialOK (boxAt 26 52) (cachedGrid 26 52) base26_52 &&
      basicTree 26 52 base26_52) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_52 : Prepared 26 52 := Or.inr ⟨base26_52,init26_52⟩
def base26_53 : Nat := baseWord 26 53
theorem init26_53 : initialOK (boxAt 26 53) (cachedGrid 26 53) base26_53 = true ∧
    basicTree 26 53 base26_53 = true := by
  have h : (initialOK (boxAt 26 53) (cachedGrid 26 53) base26_53 &&
      basicTree 26 53 base26_53) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_53 : Prepared 26 53 := Or.inr ⟨base26_53,init26_53⟩
def base26_54 : Nat := baseWord 26 54
theorem init26_54 : initialOK (boxAt 26 54) (cachedGrid 26 54) base26_54 = true ∧
    basicTree 26 54 base26_54 = true := by
  have h : (initialOK (boxAt 26 54) (cachedGrid 26 54) base26_54 &&
      basicTree 26 54 base26_54) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_54 : Prepared 26 54 := Or.inr ⟨base26_54,init26_54⟩
def base26_55 : Nat := baseWord 26 55
theorem init26_55 : initialOK (boxAt 26 55) (cachedGrid 26 55) base26_55 = true ∧
    basicTree 26 55 base26_55 = true := by
  have h : (initialOK (boxAt 26 55) (cachedGrid 26 55) base26_55 &&
      basicTree 26 55 base26_55) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_55 : Prepared 26 55 := Or.inr ⟨base26_55,init26_55⟩
def base26_56 : Nat := baseWord 26 56
theorem init26_56 : initialOK (boxAt 26 56) (cachedGrid 26 56) base26_56 = true ∧
    basicTree 26 56 base26_56 = true := by
  have h : (initialOK (boxAt 26 56) (cachedGrid 26 56) base26_56 &&
      basicTree 26 56 base26_56) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_56 : Prepared 26 56 := Or.inr ⟨base26_56,init26_56⟩
def base26_57 : Nat := baseWord 26 57
theorem init26_57 : initialOK (boxAt 26 57) (cachedGrid 26 57) base26_57 = true ∧
    basicTree 26 57 base26_57 = true := by
  have h : (initialOK (boxAt 26 57) (cachedGrid 26 57) base26_57 &&
      basicTree 26 57 base26_57) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_57 : Prepared 26 57 := Or.inr ⟨base26_57,init26_57⟩
def base26_58 : Nat := baseWord 26 58
theorem init26_58 : initialOK (boxAt 26 58) (cachedGrid 26 58) base26_58 = true ∧
    basicTree 26 58 base26_58 = true := by
  have h : (initialOK (boxAt 26 58) (cachedGrid 26 58) base26_58 &&
      basicTree 26 58 base26_58) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_58 : Prepared 26 58 := Or.inr ⟨base26_58,init26_58⟩
def base26_59 : Nat := baseWord 26 59
theorem init26_59 : initialOK (boxAt 26 59) (cachedGrid 26 59) base26_59 = true ∧
    basicTree 26 59 base26_59 = true := by
  have h : (initialOK (boxAt 26 59) (cachedGrid 26 59) base26_59 &&
      basicTree 26 59 base26_59) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_59 : Prepared 26 59 := Or.inr ⟨base26_59,init26_59⟩
def base26_60 : Nat := baseWord 26 60
theorem init26_60 : initialOK (boxAt 26 60) (cachedGrid 26 60) base26_60 = true ∧
    basicTree 26 60 base26_60 = true := by
  have h : (initialOK (boxAt 26 60) (cachedGrid 26 60) base26_60 &&
      basicTree 26 60 base26_60) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_60 : Prepared 26 60 := Or.inr ⟨base26_60,init26_60⟩
def base26_61 : Nat := baseWord 26 61
theorem init26_61 : initialOK (boxAt 26 61) (cachedGrid 26 61) base26_61 = true ∧
    basicTree 26 61 base26_61 = true := by
  have h : (initialOK (boxAt 26 61) (cachedGrid 26 61) base26_61 &&
      basicTree 26 61 base26_61) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_61 : Prepared 26 61 := Or.inr ⟨base26_61,init26_61⟩
def base26_62 : Nat := baseWord 26 62
theorem init26_62 : initialOK (boxAt 26 62) (cachedGrid 26 62) base26_62 = true ∧
    basicTree 26 62 base26_62 = true := by
  have h : (initialOK (boxAt 26 62) (cachedGrid 26 62) base26_62 &&
      basicTree 26 62 base26_62) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_62 : Prepared 26 62 := Or.inr ⟨base26_62,init26_62⟩
def base26_63 : Nat := baseWord 26 63
theorem init26_63 : initialOK (boxAt 26 63) (cachedGrid 26 63) base26_63 = true ∧
    basicTree 26 63 base26_63 = true := by
  have h : (initialOK (boxAt 26 63) (cachedGrid 26 63) base26_63 &&
      basicTree 26 63 base26_63) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_63 : Prepared 26 63 := Or.inr ⟨base26_63,init26_63⟩

end Stage8Universal.D512
