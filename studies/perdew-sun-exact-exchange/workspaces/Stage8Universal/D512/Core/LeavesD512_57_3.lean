import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base57_48 : Nat := baseWord 57 48
theorem init57_48 : initialOK (boxAt 57 48) (cachedGrid 57 48) base57_48 = true ∧
    basicTree 57 48 base57_48 = true := by
  have h : (initialOK (boxAt 57 48) (cachedGrid 57 48) base57_48 &&
      basicTree 57 48 base57_48) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_48 : Prepared 57 48 := Or.inr ⟨base57_48,init57_48⟩
def base57_49 : Nat := baseWord 57 49
theorem init57_49 : initialOK (boxAt 57 49) (cachedGrid 57 49) base57_49 = true ∧
    basicTree 57 49 base57_49 = true := by
  have h : (initialOK (boxAt 57 49) (cachedGrid 57 49) base57_49 &&
      basicTree 57 49 base57_49) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_49 : Prepared 57 49 := Or.inr ⟨base57_49,init57_49⟩
def base57_50 : Nat := baseWord 57 50
theorem init57_50 : initialOK (boxAt 57 50) (cachedGrid 57 50) base57_50 = true ∧
    basicTree 57 50 base57_50 = true := by
  have h : (initialOK (boxAt 57 50) (cachedGrid 57 50) base57_50 &&
      basicTree 57 50 base57_50) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_50 : Prepared 57 50 := Or.inr ⟨base57_50,init57_50⟩
def base57_51 : Nat := baseWord 57 51
theorem init57_51 : initialOK (boxAt 57 51) (cachedGrid 57 51) base57_51 = true ∧
    basicTree 57 51 base57_51 = true := by
  have h : (initialOK (boxAt 57 51) (cachedGrid 57 51) base57_51 &&
      basicTree 57 51 base57_51) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_51 : Prepared 57 51 := Or.inr ⟨base57_51,init57_51⟩
def base57_52 : Nat := baseWord 57 52
theorem init57_52 : initialOK (boxAt 57 52) (cachedGrid 57 52) base57_52 = true ∧
    basicTree 57 52 base57_52 = true := by
  have h : (initialOK (boxAt 57 52) (cachedGrid 57 52) base57_52 &&
      basicTree 57 52 base57_52) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_52 : Prepared 57 52 := Or.inr ⟨base57_52,init57_52⟩
def base57_53 : Nat := baseWord 57 53
theorem init57_53 : initialOK (boxAt 57 53) (cachedGrid 57 53) base57_53 = true ∧
    basicTree 57 53 base57_53 = true := by
  have h : (initialOK (boxAt 57 53) (cachedGrid 57 53) base57_53 &&
      basicTree 57 53 base57_53) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_53 : Prepared 57 53 := Or.inr ⟨base57_53,init57_53⟩
def base57_54 : Nat := baseWord 57 54
theorem init57_54 : initialOK (boxAt 57 54) (cachedGrid 57 54) base57_54 = true ∧
    basicTree 57 54 base57_54 = true := by
  have h : (initialOK (boxAt 57 54) (cachedGrid 57 54) base57_54 &&
      basicTree 57 54 base57_54) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_54 : Prepared 57 54 := Or.inr ⟨base57_54,init57_54⟩
def base57_55 : Nat := baseWord 57 55
theorem init57_55 : initialOK (boxAt 57 55) (cachedGrid 57 55) base57_55 = true ∧
    basicTree 57 55 base57_55 = true := by
  have h : (initialOK (boxAt 57 55) (cachedGrid 57 55) base57_55 &&
      basicTree 57 55 base57_55) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_55 : Prepared 57 55 := Or.inr ⟨base57_55,init57_55⟩
def base57_56 : Nat := baseWord 57 56
theorem init57_56 : initialOK (boxAt 57 56) (cachedGrid 57 56) base57_56 = true ∧
    basicTree 57 56 base57_56 = true := by
  have h : (initialOK (boxAt 57 56) (cachedGrid 57 56) base57_56 &&
      basicTree 57 56 base57_56) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_56 : Prepared 57 56 := Or.inr ⟨base57_56,init57_56⟩
def base57_57 : Nat := baseWord 57 57
theorem init57_57 : initialOK (boxAt 57 57) (cachedGrid 57 57) base57_57 = true ∧
    basicTree 57 57 base57_57 = true := by
  have h : (initialOK (boxAt 57 57) (cachedGrid 57 57) base57_57 &&
      basicTree 57 57 base57_57) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_57 : Prepared 57 57 := Or.inr ⟨base57_57,init57_57⟩
def base57_58 : Nat := baseWord 57 58
theorem init57_58 : initialOK (boxAt 57 58) (cachedGrid 57 58) base57_58 = true ∧
    basicTree 57 58 base57_58 = true := by
  have h : (initialOK (boxAt 57 58) (cachedGrid 57 58) base57_58 &&
      basicTree 57 58 base57_58) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_58 : Prepared 57 58 := Or.inr ⟨base57_58,init57_58⟩
def base57_59 : Nat := baseWord 57 59
theorem init57_59 : initialOK (boxAt 57 59) (cachedGrid 57 59) base57_59 = true ∧
    basicTree 57 59 base57_59 = true := by
  have h : (initialOK (boxAt 57 59) (cachedGrid 57 59) base57_59 &&
      basicTree 57 59 base57_59) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_59 : Prepared 57 59 := Or.inr ⟨base57_59,init57_59⟩
def base57_60 : Nat := baseWord 57 60
theorem init57_60 : initialOK (boxAt 57 60) (cachedGrid 57 60) base57_60 = true ∧
    basicTree 57 60 base57_60 = true := by
  have h : (initialOK (boxAt 57 60) (cachedGrid 57 60) base57_60 &&
      basicTree 57 60 base57_60) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_60 : Prepared 57 60 := Or.inr ⟨base57_60,init57_60⟩
def base57_61 : Nat := baseWord 57 61
theorem init57_61 : initialOK (boxAt 57 61) (cachedGrid 57 61) base57_61 = true ∧
    basicTree 57 61 base57_61 = true := by
  have h : (initialOK (boxAt 57 61) (cachedGrid 57 61) base57_61 &&
      basicTree 57 61 base57_61) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_61 : Prepared 57 61 := Or.inr ⟨base57_61,init57_61⟩
def base57_62 : Nat := baseWord 57 62
theorem init57_62 : initialOK (boxAt 57 62) (cachedGrid 57 62) base57_62 = true ∧
    basicTree 57 62 base57_62 = true := by
  have h : (initialOK (boxAt 57 62) (cachedGrid 57 62) base57_62 &&
      basicTree 57 62 base57_62) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_62 : Prepared 57 62 := Or.inr ⟨base57_62,init57_62⟩
def base57_63 : Nat := baseWord 57 63
theorem init57_63 : initialOK (boxAt 57 63) (cachedGrid 57 63) base57_63 = true ∧
    basicTree 57 63 base57_63 = true := by
  have h : (initialOK (boxAt 57 63) (cachedGrid 57 63) base57_63 &&
      basicTree 57 63 base57_63) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_63 : Prepared 57 63 := Or.inr ⟨base57_63,init57_63⟩

end Stage8Universal.D512
