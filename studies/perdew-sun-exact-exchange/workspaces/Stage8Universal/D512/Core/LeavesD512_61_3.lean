import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base61_48 : Nat := baseWord 61 48
theorem init61_48 : initialOK (boxAt 61 48) (cachedGrid 61 48) base61_48 = true ∧
    basicTree 61 48 base61_48 = true := by
  have h : (initialOK (boxAt 61 48) (cachedGrid 61 48) base61_48 &&
      basicTree 61 48 base61_48) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_48 : Prepared 61 48 := Or.inr ⟨base61_48,init61_48⟩
def base61_49 : Nat := baseWord 61 49
theorem init61_49 : initialOK (boxAt 61 49) (cachedGrid 61 49) base61_49 = true ∧
    basicTree 61 49 base61_49 = true := by
  have h : (initialOK (boxAt 61 49) (cachedGrid 61 49) base61_49 &&
      basicTree 61 49 base61_49) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_49 : Prepared 61 49 := Or.inr ⟨base61_49,init61_49⟩
def base61_50 : Nat := baseWord 61 50
theorem init61_50 : initialOK (boxAt 61 50) (cachedGrid 61 50) base61_50 = true ∧
    basicTree 61 50 base61_50 = true := by
  have h : (initialOK (boxAt 61 50) (cachedGrid 61 50) base61_50 &&
      basicTree 61 50 base61_50) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_50 : Prepared 61 50 := Or.inr ⟨base61_50,init61_50⟩
def base61_51 : Nat := baseWord 61 51
theorem init61_51 : initialOK (boxAt 61 51) (cachedGrid 61 51) base61_51 = true ∧
    basicTree 61 51 base61_51 = true := by
  have h : (initialOK (boxAt 61 51) (cachedGrid 61 51) base61_51 &&
      basicTree 61 51 base61_51) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_51 : Prepared 61 51 := Or.inr ⟨base61_51,init61_51⟩
def base61_52 : Nat := baseWord 61 52
theorem init61_52 : initialOK (boxAt 61 52) (cachedGrid 61 52) base61_52 = true ∧
    basicTree 61 52 base61_52 = true := by
  have h : (initialOK (boxAt 61 52) (cachedGrid 61 52) base61_52 &&
      basicTree 61 52 base61_52) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_52 : Prepared 61 52 := Or.inr ⟨base61_52,init61_52⟩
def base61_53 : Nat := baseWord 61 53
theorem init61_53 : initialOK (boxAt 61 53) (cachedGrid 61 53) base61_53 = true ∧
    basicTree 61 53 base61_53 = true := by
  have h : (initialOK (boxAt 61 53) (cachedGrid 61 53) base61_53 &&
      basicTree 61 53 base61_53) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_53 : Prepared 61 53 := Or.inr ⟨base61_53,init61_53⟩
def base61_54 : Nat := baseWord 61 54
theorem init61_54 : initialOK (boxAt 61 54) (cachedGrid 61 54) base61_54 = true ∧
    basicTree 61 54 base61_54 = true := by
  have h : (initialOK (boxAt 61 54) (cachedGrid 61 54) base61_54 &&
      basicTree 61 54 base61_54) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_54 : Prepared 61 54 := Or.inr ⟨base61_54,init61_54⟩
def base61_55 : Nat := baseWord 61 55
theorem init61_55 : initialOK (boxAt 61 55) (cachedGrid 61 55) base61_55 = true ∧
    basicTree 61 55 base61_55 = true := by
  have h : (initialOK (boxAt 61 55) (cachedGrid 61 55) base61_55 &&
      basicTree 61 55 base61_55) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_55 : Prepared 61 55 := Or.inr ⟨base61_55,init61_55⟩
def base61_56 : Nat := baseWord 61 56
theorem init61_56 : initialOK (boxAt 61 56) (cachedGrid 61 56) base61_56 = true ∧
    basicTree 61 56 base61_56 = true := by
  have h : (initialOK (boxAt 61 56) (cachedGrid 61 56) base61_56 &&
      basicTree 61 56 base61_56) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_56 : Prepared 61 56 := Or.inr ⟨base61_56,init61_56⟩
def base61_57 : Nat := baseWord 61 57
theorem init61_57 : initialOK (boxAt 61 57) (cachedGrid 61 57) base61_57 = true ∧
    basicTree 61 57 base61_57 = true := by
  have h : (initialOK (boxAt 61 57) (cachedGrid 61 57) base61_57 &&
      basicTree 61 57 base61_57) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_57 : Prepared 61 57 := Or.inr ⟨base61_57,init61_57⟩
def base61_58 : Nat := baseWord 61 58
theorem init61_58 : initialOK (boxAt 61 58) (cachedGrid 61 58) base61_58 = true ∧
    basicTree 61 58 base61_58 = true := by
  have h : (initialOK (boxAt 61 58) (cachedGrid 61 58) base61_58 &&
      basicTree 61 58 base61_58) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_58 : Prepared 61 58 := Or.inr ⟨base61_58,init61_58⟩
def base61_59 : Nat := baseWord 61 59
theorem init61_59 : initialOK (boxAt 61 59) (cachedGrid 61 59) base61_59 = true ∧
    basicTree 61 59 base61_59 = true := by
  have h : (initialOK (boxAt 61 59) (cachedGrid 61 59) base61_59 &&
      basicTree 61 59 base61_59) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_59 : Prepared 61 59 := Or.inr ⟨base61_59,init61_59⟩
def base61_60 : Nat := baseWord 61 60
theorem init61_60 : initialOK (boxAt 61 60) (cachedGrid 61 60) base61_60 = true ∧
    basicTree 61 60 base61_60 = true := by
  have h : (initialOK (boxAt 61 60) (cachedGrid 61 60) base61_60 &&
      basicTree 61 60 base61_60) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_60 : Prepared 61 60 := Or.inr ⟨base61_60,init61_60⟩
def base61_61 : Nat := baseWord 61 61
theorem init61_61 : initialOK (boxAt 61 61) (cachedGrid 61 61) base61_61 = true ∧
    basicTree 61 61 base61_61 = true := by
  have h : (initialOK (boxAt 61 61) (cachedGrid 61 61) base61_61 &&
      basicTree 61 61 base61_61) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_61 : Prepared 61 61 := Or.inr ⟨base61_61,init61_61⟩
def base61_62 : Nat := baseWord 61 62
theorem init61_62 : initialOK (boxAt 61 62) (cachedGrid 61 62) base61_62 = true ∧
    basicTree 61 62 base61_62 = true := by
  have h : (initialOK (boxAt 61 62) (cachedGrid 61 62) base61_62 &&
      basicTree 61 62 base61_62) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_62 : Prepared 61 62 := Or.inr ⟨base61_62,init61_62⟩
def base61_63 : Nat := baseWord 61 63
theorem init61_63 : initialOK (boxAt 61 63) (cachedGrid 61 63) base61_63 = true ∧
    basicTree 61 63 base61_63 = true := by
  have h : (initialOK (boxAt 61 63) (cachedGrid 61 63) base61_63 &&
      basicTree 61 63 base61_63) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_63 : Prepared 61 63 := Or.inr ⟨base61_63,init61_63⟩

end Stage8Universal.D512
