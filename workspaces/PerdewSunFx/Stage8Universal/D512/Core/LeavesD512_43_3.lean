import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base43_48 : Nat := baseWord 43 48
theorem init43_48 : initialOK (boxAt 43 48) (cachedGrid 43 48) base43_48 = true ∧
    basicTree 43 48 base43_48 = true := by
  have h : (initialOK (boxAt 43 48) (cachedGrid 43 48) base43_48 &&
      basicTree 43 48 base43_48) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_48 : Prepared 43 48 := Or.inr ⟨base43_48,init43_48⟩
def base43_49 : Nat := baseWord 43 49
theorem init43_49 : initialOK (boxAt 43 49) (cachedGrid 43 49) base43_49 = true ∧
    basicTree 43 49 base43_49 = true := by
  have h : (initialOK (boxAt 43 49) (cachedGrid 43 49) base43_49 &&
      basicTree 43 49 base43_49) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_49 : Prepared 43 49 := Or.inr ⟨base43_49,init43_49⟩
def base43_50 : Nat := baseWord 43 50
theorem init43_50 : initialOK (boxAt 43 50) (cachedGrid 43 50) base43_50 = true ∧
    basicTree 43 50 base43_50 = true := by
  have h : (initialOK (boxAt 43 50) (cachedGrid 43 50) base43_50 &&
      basicTree 43 50 base43_50) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_50 : Prepared 43 50 := Or.inr ⟨base43_50,init43_50⟩
def base43_51 : Nat := baseWord 43 51
theorem init43_51 : initialOK (boxAt 43 51) (cachedGrid 43 51) base43_51 = true ∧
    basicTree 43 51 base43_51 = true := by
  have h : (initialOK (boxAt 43 51) (cachedGrid 43 51) base43_51 &&
      basicTree 43 51 base43_51) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_51 : Prepared 43 51 := Or.inr ⟨base43_51,init43_51⟩
def base43_52 : Nat := baseWord 43 52
theorem init43_52 : initialOK (boxAt 43 52) (cachedGrid 43 52) base43_52 = true ∧
    basicTree 43 52 base43_52 = true := by
  have h : (initialOK (boxAt 43 52) (cachedGrid 43 52) base43_52 &&
      basicTree 43 52 base43_52) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_52 : Prepared 43 52 := Or.inr ⟨base43_52,init43_52⟩
def base43_53 : Nat := baseWord 43 53
theorem init43_53 : initialOK (boxAt 43 53) (cachedGrid 43 53) base43_53 = true ∧
    basicTree 43 53 base43_53 = true := by
  have h : (initialOK (boxAt 43 53) (cachedGrid 43 53) base43_53 &&
      basicTree 43 53 base43_53) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_53 : Prepared 43 53 := Or.inr ⟨base43_53,init43_53⟩
def base43_54 : Nat := baseWord 43 54
theorem init43_54 : initialOK (boxAt 43 54) (cachedGrid 43 54) base43_54 = true ∧
    basicTree 43 54 base43_54 = true := by
  have h : (initialOK (boxAt 43 54) (cachedGrid 43 54) base43_54 &&
      basicTree 43 54 base43_54) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_54 : Prepared 43 54 := Or.inr ⟨base43_54,init43_54⟩
def base43_55 : Nat := baseWord 43 55
theorem init43_55 : initialOK (boxAt 43 55) (cachedGrid 43 55) base43_55 = true ∧
    basicTree 43 55 base43_55 = true := by
  have h : (initialOK (boxAt 43 55) (cachedGrid 43 55) base43_55 &&
      basicTree 43 55 base43_55) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_55 : Prepared 43 55 := Or.inr ⟨base43_55,init43_55⟩
def base43_56 : Nat := baseWord 43 56
theorem init43_56 : initialOK (boxAt 43 56) (cachedGrid 43 56) base43_56 = true ∧
    basicTree 43 56 base43_56 = true := by
  have h : (initialOK (boxAt 43 56) (cachedGrid 43 56) base43_56 &&
      basicTree 43 56 base43_56) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_56 : Prepared 43 56 := Or.inr ⟨base43_56,init43_56⟩
def base43_57 : Nat := baseWord 43 57
theorem init43_57 : initialOK (boxAt 43 57) (cachedGrid 43 57) base43_57 = true ∧
    basicTree 43 57 base43_57 = true := by
  have h : (initialOK (boxAt 43 57) (cachedGrid 43 57) base43_57 &&
      basicTree 43 57 base43_57) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_57 : Prepared 43 57 := Or.inr ⟨base43_57,init43_57⟩
def base43_58 : Nat := baseWord 43 58
theorem init43_58 : initialOK (boxAt 43 58) (cachedGrid 43 58) base43_58 = true ∧
    basicTree 43 58 base43_58 = true := by
  have h : (initialOK (boxAt 43 58) (cachedGrid 43 58) base43_58 &&
      basicTree 43 58 base43_58) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_58 : Prepared 43 58 := Or.inr ⟨base43_58,init43_58⟩
def base43_59 : Nat := baseWord 43 59
theorem init43_59 : initialOK (boxAt 43 59) (cachedGrid 43 59) base43_59 = true ∧
    basicTree 43 59 base43_59 = true := by
  have h : (initialOK (boxAt 43 59) (cachedGrid 43 59) base43_59 &&
      basicTree 43 59 base43_59) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_59 : Prepared 43 59 := Or.inr ⟨base43_59,init43_59⟩
def base43_60 : Nat := baseWord 43 60
theorem init43_60 : initialOK (boxAt 43 60) (cachedGrid 43 60) base43_60 = true ∧
    basicTree 43 60 base43_60 = true := by
  have h : (initialOK (boxAt 43 60) (cachedGrid 43 60) base43_60 &&
      basicTree 43 60 base43_60) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_60 : Prepared 43 60 := Or.inr ⟨base43_60,init43_60⟩
def base43_61 : Nat := baseWord 43 61
theorem init43_61 : initialOK (boxAt 43 61) (cachedGrid 43 61) base43_61 = true ∧
    basicTree 43 61 base43_61 = true := by
  have h : (initialOK (boxAt 43 61) (cachedGrid 43 61) base43_61 &&
      basicTree 43 61 base43_61) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_61 : Prepared 43 61 := Or.inr ⟨base43_61,init43_61⟩
def base43_62 : Nat := baseWord 43 62
theorem init43_62 : initialOK (boxAt 43 62) (cachedGrid 43 62) base43_62 = true ∧
    basicTree 43 62 base43_62 = true := by
  have h : (initialOK (boxAt 43 62) (cachedGrid 43 62) base43_62 &&
      basicTree 43 62 base43_62) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_62 : Prepared 43 62 := Or.inr ⟨base43_62,init43_62⟩
def base43_63 : Nat := baseWord 43 63
theorem init43_63 : initialOK (boxAt 43 63) (cachedGrid 43 63) base43_63 = true ∧
    basicTree 43 63 base43_63 = true := by
  have h : (initialOK (boxAt 43 63) (cachedGrid 43 63) base43_63 &&
      basicTree 43 63 base43_63) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_63 : Prepared 43 63 := Or.inr ⟨base43_63,init43_63⟩

end Stage8Universal.D512
