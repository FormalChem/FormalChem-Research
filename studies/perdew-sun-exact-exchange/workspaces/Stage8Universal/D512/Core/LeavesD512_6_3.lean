import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_48 : Nat := baseWord 6 48
theorem init6_48 : initialOK (boxAt 6 48) (cachedGrid 6 48) base6_48 = true ∧
    basicTree 6 48 base6_48 = true := by
  have h : (initialOK (boxAt 6 48) (cachedGrid 6 48) base6_48 &&
      basicTree 6 48 base6_48) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_48 : Prepared 6 48 := Or.inr ⟨base6_48,init6_48⟩
def base6_49 : Nat := baseWord 6 49
theorem init6_49 : initialOK (boxAt 6 49) (cachedGrid 6 49) base6_49 = true ∧
    basicTree 6 49 base6_49 = true := by
  have h : (initialOK (boxAt 6 49) (cachedGrid 6 49) base6_49 &&
      basicTree 6 49 base6_49) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_49 : Prepared 6 49 := Or.inr ⟨base6_49,init6_49⟩
def base6_50 : Nat := baseWord 6 50
theorem init6_50 : initialOK (boxAt 6 50) (cachedGrid 6 50) base6_50 = true ∧
    basicTree 6 50 base6_50 = true := by
  have h : (initialOK (boxAt 6 50) (cachedGrid 6 50) base6_50 &&
      basicTree 6 50 base6_50) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_50 : Prepared 6 50 := Or.inr ⟨base6_50,init6_50⟩
def base6_51 : Nat := baseWord 6 51
theorem init6_51 : initialOK (boxAt 6 51) (cachedGrid 6 51) base6_51 = true ∧
    basicTree 6 51 base6_51 = true := by
  have h : (initialOK (boxAt 6 51) (cachedGrid 6 51) base6_51 &&
      basicTree 6 51 base6_51) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_51 : Prepared 6 51 := Or.inr ⟨base6_51,init6_51⟩
def base6_52 : Nat := baseWord 6 52
theorem init6_52 : initialOK (boxAt 6 52) (cachedGrid 6 52) base6_52 = true ∧
    basicTree 6 52 base6_52 = true := by
  have h : (initialOK (boxAt 6 52) (cachedGrid 6 52) base6_52 &&
      basicTree 6 52 base6_52) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_52 : Prepared 6 52 := Or.inr ⟨base6_52,init6_52⟩
def base6_53 : Nat := baseWord 6 53
theorem init6_53 : initialOK (boxAt 6 53) (cachedGrid 6 53) base6_53 = true ∧
    basicTree 6 53 base6_53 = true := by
  have h : (initialOK (boxAt 6 53) (cachedGrid 6 53) base6_53 &&
      basicTree 6 53 base6_53) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_53 : Prepared 6 53 := Or.inr ⟨base6_53,init6_53⟩
def base6_54 : Nat := baseWord 6 54
theorem init6_54 : initialOK (boxAt 6 54) (cachedGrid 6 54) base6_54 = true ∧
    basicTree 6 54 base6_54 = true := by
  have h : (initialOK (boxAt 6 54) (cachedGrid 6 54) base6_54 &&
      basicTree 6 54 base6_54) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_54 : Prepared 6 54 := Or.inr ⟨base6_54,init6_54⟩
def base6_55 : Nat := baseWord 6 55
theorem init6_55 : initialOK (boxAt 6 55) (cachedGrid 6 55) base6_55 = true ∧
    basicTree 6 55 base6_55 = true := by
  have h : (initialOK (boxAt 6 55) (cachedGrid 6 55) base6_55 &&
      basicTree 6 55 base6_55) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_55 : Prepared 6 55 := Or.inr ⟨base6_55,init6_55⟩
def base6_56 : Nat := baseWord 6 56
theorem init6_56 : initialOK (boxAt 6 56) (cachedGrid 6 56) base6_56 = true ∧
    basicTree 6 56 base6_56 = true := by
  have h : (initialOK (boxAt 6 56) (cachedGrid 6 56) base6_56 &&
      basicTree 6 56 base6_56) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_56 : Prepared 6 56 := Or.inr ⟨base6_56,init6_56⟩
def base6_57 : Nat := baseWord 6 57
theorem init6_57 : initialOK (boxAt 6 57) (cachedGrid 6 57) base6_57 = true ∧
    basicTree 6 57 base6_57 = true := by
  have h : (initialOK (boxAt 6 57) (cachedGrid 6 57) base6_57 &&
      basicTree 6 57 base6_57) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_57 : Prepared 6 57 := Or.inr ⟨base6_57,init6_57⟩
def base6_58 : Nat := baseWord 6 58
theorem init6_58 : initialOK (boxAt 6 58) (cachedGrid 6 58) base6_58 = true ∧
    basicTree 6 58 base6_58 = true := by
  have h : (initialOK (boxAt 6 58) (cachedGrid 6 58) base6_58 &&
      basicTree 6 58 base6_58) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_58 : Prepared 6 58 := Or.inr ⟨base6_58,init6_58⟩
def base6_59 : Nat := baseWord 6 59
theorem init6_59 : initialOK (boxAt 6 59) (cachedGrid 6 59) base6_59 = true ∧
    basicTree 6 59 base6_59 = true := by
  have h : (initialOK (boxAt 6 59) (cachedGrid 6 59) base6_59 &&
      basicTree 6 59 base6_59) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_59 : Prepared 6 59 := Or.inr ⟨base6_59,init6_59⟩
def base6_60 : Nat := baseWord 6 60
theorem init6_60 : initialOK (boxAt 6 60) (cachedGrid 6 60) base6_60 = true ∧
    basicTree 6 60 base6_60 = true := by
  have h : (initialOK (boxAt 6 60) (cachedGrid 6 60) base6_60 &&
      basicTree 6 60 base6_60) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_60 : Prepared 6 60 := Or.inr ⟨base6_60,init6_60⟩
def base6_61 : Nat := baseWord 6 61
theorem init6_61 : initialOK (boxAt 6 61) (cachedGrid 6 61) base6_61 = true ∧
    basicTree 6 61 base6_61 = true := by
  have h : (initialOK (boxAt 6 61) (cachedGrid 6 61) base6_61 &&
      basicTree 6 61 base6_61) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_61 : Prepared 6 61 := Or.inr ⟨base6_61,init6_61⟩
def base6_62 : Nat := baseWord 6 62
theorem init6_62 : initialOK (boxAt 6 62) (cachedGrid 6 62) base6_62 = true ∧
    basicTree 6 62 base6_62 = true := by
  have h : (initialOK (boxAt 6 62) (cachedGrid 6 62) base6_62 &&
      basicTree 6 62 base6_62) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_62 : Prepared 6 62 := Or.inr ⟨base6_62,init6_62⟩
def base6_63 : Nat := baseWord 6 63
theorem init6_63 : initialOK (boxAt 6 63) (cachedGrid 6 63) base6_63 = true ∧
    basicTree 6 63 base6_63 = true := by
  have h : (initialOK (boxAt 6 63) (cachedGrid 6 63) base6_63 &&
      basicTree 6 63 base6_63) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_63 : Prepared 6 63 := Or.inr ⟨base6_63,init6_63⟩

end Stage8Universal.D512
