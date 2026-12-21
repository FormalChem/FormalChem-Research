import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base23_48 : Nat := baseWord 23 48
theorem init23_48 : initialOK (boxAt 23 48) (cachedGrid 23 48) base23_48 = true ∧
    basicTree 23 48 base23_48 = true := by
  have h : (initialOK (boxAt 23 48) (cachedGrid 23 48) base23_48 &&
      basicTree 23 48 base23_48) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_48 : Prepared 23 48 := Or.inr ⟨base23_48,init23_48⟩
def base23_49 : Nat := baseWord 23 49
theorem init23_49 : initialOK (boxAt 23 49) (cachedGrid 23 49) base23_49 = true ∧
    basicTree 23 49 base23_49 = true := by
  have h : (initialOK (boxAt 23 49) (cachedGrid 23 49) base23_49 &&
      basicTree 23 49 base23_49) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_49 : Prepared 23 49 := Or.inr ⟨base23_49,init23_49⟩
def base23_50 : Nat := baseWord 23 50
theorem init23_50 : initialOK (boxAt 23 50) (cachedGrid 23 50) base23_50 = true ∧
    basicTree 23 50 base23_50 = true := by
  have h : (initialOK (boxAt 23 50) (cachedGrid 23 50) base23_50 &&
      basicTree 23 50 base23_50) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_50 : Prepared 23 50 := Or.inr ⟨base23_50,init23_50⟩
def base23_51 : Nat := baseWord 23 51
theorem init23_51 : initialOK (boxAt 23 51) (cachedGrid 23 51) base23_51 = true ∧
    basicTree 23 51 base23_51 = true := by
  have h : (initialOK (boxAt 23 51) (cachedGrid 23 51) base23_51 &&
      basicTree 23 51 base23_51) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_51 : Prepared 23 51 := Or.inr ⟨base23_51,init23_51⟩
def base23_52 : Nat := baseWord 23 52
theorem init23_52 : initialOK (boxAt 23 52) (cachedGrid 23 52) base23_52 = true ∧
    basicTree 23 52 base23_52 = true := by
  have h : (initialOK (boxAt 23 52) (cachedGrid 23 52) base23_52 &&
      basicTree 23 52 base23_52) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_52 : Prepared 23 52 := Or.inr ⟨base23_52,init23_52⟩
def base23_53 : Nat := baseWord 23 53
theorem init23_53 : initialOK (boxAt 23 53) (cachedGrid 23 53) base23_53 = true ∧
    basicTree 23 53 base23_53 = true := by
  have h : (initialOK (boxAt 23 53) (cachedGrid 23 53) base23_53 &&
      basicTree 23 53 base23_53) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_53 : Prepared 23 53 := Or.inr ⟨base23_53,init23_53⟩
def base23_54 : Nat := baseWord 23 54
theorem init23_54 : initialOK (boxAt 23 54) (cachedGrid 23 54) base23_54 = true ∧
    basicTree 23 54 base23_54 = true := by
  have h : (initialOK (boxAt 23 54) (cachedGrid 23 54) base23_54 &&
      basicTree 23 54 base23_54) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_54 : Prepared 23 54 := Or.inr ⟨base23_54,init23_54⟩
def base23_55 : Nat := baseWord 23 55
theorem init23_55 : initialOK (boxAt 23 55) (cachedGrid 23 55) base23_55 = true ∧
    basicTree 23 55 base23_55 = true := by
  have h : (initialOK (boxAt 23 55) (cachedGrid 23 55) base23_55 &&
      basicTree 23 55 base23_55) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_55 : Prepared 23 55 := Or.inr ⟨base23_55,init23_55⟩
def base23_56 : Nat := baseWord 23 56
theorem init23_56 : initialOK (boxAt 23 56) (cachedGrid 23 56) base23_56 = true ∧
    basicTree 23 56 base23_56 = true := by
  have h : (initialOK (boxAt 23 56) (cachedGrid 23 56) base23_56 &&
      basicTree 23 56 base23_56) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_56 : Prepared 23 56 := Or.inr ⟨base23_56,init23_56⟩
def base23_57 : Nat := baseWord 23 57
theorem init23_57 : initialOK (boxAt 23 57) (cachedGrid 23 57) base23_57 = true ∧
    basicTree 23 57 base23_57 = true := by
  have h : (initialOK (boxAt 23 57) (cachedGrid 23 57) base23_57 &&
      basicTree 23 57 base23_57) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_57 : Prepared 23 57 := Or.inr ⟨base23_57,init23_57⟩
def base23_58 : Nat := baseWord 23 58
theorem init23_58 : initialOK (boxAt 23 58) (cachedGrid 23 58) base23_58 = true ∧
    basicTree 23 58 base23_58 = true := by
  have h : (initialOK (boxAt 23 58) (cachedGrid 23 58) base23_58 &&
      basicTree 23 58 base23_58) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_58 : Prepared 23 58 := Or.inr ⟨base23_58,init23_58⟩
def base23_59 : Nat := baseWord 23 59
theorem init23_59 : initialOK (boxAt 23 59) (cachedGrid 23 59) base23_59 = true ∧
    basicTree 23 59 base23_59 = true := by
  have h : (initialOK (boxAt 23 59) (cachedGrid 23 59) base23_59 &&
      basicTree 23 59 base23_59) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_59 : Prepared 23 59 := Or.inr ⟨base23_59,init23_59⟩
def base23_60 : Nat := baseWord 23 60
theorem init23_60 : initialOK (boxAt 23 60) (cachedGrid 23 60) base23_60 = true ∧
    basicTree 23 60 base23_60 = true := by
  have h : (initialOK (boxAt 23 60) (cachedGrid 23 60) base23_60 &&
      basicTree 23 60 base23_60) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_60 : Prepared 23 60 := Or.inr ⟨base23_60,init23_60⟩
def base23_61 : Nat := baseWord 23 61
theorem init23_61 : initialOK (boxAt 23 61) (cachedGrid 23 61) base23_61 = true ∧
    basicTree 23 61 base23_61 = true := by
  have h : (initialOK (boxAt 23 61) (cachedGrid 23 61) base23_61 &&
      basicTree 23 61 base23_61) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_61 : Prepared 23 61 := Or.inr ⟨base23_61,init23_61⟩
def base23_62 : Nat := baseWord 23 62
theorem init23_62 : initialOK (boxAt 23 62) (cachedGrid 23 62) base23_62 = true ∧
    basicTree 23 62 base23_62 = true := by
  have h : (initialOK (boxAt 23 62) (cachedGrid 23 62) base23_62 &&
      basicTree 23 62 base23_62) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_62 : Prepared 23 62 := Or.inr ⟨base23_62,init23_62⟩
def base23_63 : Nat := baseWord 23 63
theorem init23_63 : initialOK (boxAt 23 63) (cachedGrid 23 63) base23_63 = true ∧
    basicTree 23 63 base23_63 = true := by
  have h : (initialOK (boxAt 23 63) (cachedGrid 23 63) base23_63 &&
      basicTree 23 63 base23_63) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_63 : Prepared 23 63 := Or.inr ⟨base23_63,init23_63⟩

end Stage8Universal.D512
