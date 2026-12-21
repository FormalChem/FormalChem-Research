import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base12_48 : Nat := baseWord 12 48
theorem init12_48 : initialOK (boxAt 12 48) (cachedGrid 12 48) base12_48 = true ∧
    basicTree 12 48 base12_48 = true := by
  have h : (initialOK (boxAt 12 48) (cachedGrid 12 48) base12_48 &&
      basicTree 12 48 base12_48) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_48 : Prepared 12 48 := Or.inr ⟨base12_48,init12_48⟩
def base12_49 : Nat := baseWord 12 49
theorem init12_49 : initialOK (boxAt 12 49) (cachedGrid 12 49) base12_49 = true ∧
    basicTree 12 49 base12_49 = true := by
  have h : (initialOK (boxAt 12 49) (cachedGrid 12 49) base12_49 &&
      basicTree 12 49 base12_49) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_49 : Prepared 12 49 := Or.inr ⟨base12_49,init12_49⟩
def base12_50 : Nat := baseWord 12 50
theorem init12_50 : initialOK (boxAt 12 50) (cachedGrid 12 50) base12_50 = true ∧
    basicTree 12 50 base12_50 = true := by
  have h : (initialOK (boxAt 12 50) (cachedGrid 12 50) base12_50 &&
      basicTree 12 50 base12_50) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_50 : Prepared 12 50 := Or.inr ⟨base12_50,init12_50⟩
def base12_51 : Nat := baseWord 12 51
theorem init12_51 : initialOK (boxAt 12 51) (cachedGrid 12 51) base12_51 = true ∧
    basicTree 12 51 base12_51 = true := by
  have h : (initialOK (boxAt 12 51) (cachedGrid 12 51) base12_51 &&
      basicTree 12 51 base12_51) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_51 : Prepared 12 51 := Or.inr ⟨base12_51,init12_51⟩
def base12_52 : Nat := baseWord 12 52
theorem init12_52 : initialOK (boxAt 12 52) (cachedGrid 12 52) base12_52 = true ∧
    basicTree 12 52 base12_52 = true := by
  have h : (initialOK (boxAt 12 52) (cachedGrid 12 52) base12_52 &&
      basicTree 12 52 base12_52) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_52 : Prepared 12 52 := Or.inr ⟨base12_52,init12_52⟩
def base12_53 : Nat := baseWord 12 53
theorem init12_53 : initialOK (boxAt 12 53) (cachedGrid 12 53) base12_53 = true ∧
    basicTree 12 53 base12_53 = true := by
  have h : (initialOK (boxAt 12 53) (cachedGrid 12 53) base12_53 &&
      basicTree 12 53 base12_53) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_53 : Prepared 12 53 := Or.inr ⟨base12_53,init12_53⟩
def base12_54 : Nat := baseWord 12 54
theorem init12_54 : initialOK (boxAt 12 54) (cachedGrid 12 54) base12_54 = true ∧
    basicTree 12 54 base12_54 = true := by
  have h : (initialOK (boxAt 12 54) (cachedGrid 12 54) base12_54 &&
      basicTree 12 54 base12_54) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_54 : Prepared 12 54 := Or.inr ⟨base12_54,init12_54⟩
def base12_55 : Nat := baseWord 12 55
theorem init12_55 : initialOK (boxAt 12 55) (cachedGrid 12 55) base12_55 = true ∧
    basicTree 12 55 base12_55 = true := by
  have h : (initialOK (boxAt 12 55) (cachedGrid 12 55) base12_55 &&
      basicTree 12 55 base12_55) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_55 : Prepared 12 55 := Or.inr ⟨base12_55,init12_55⟩
def base12_56 : Nat := baseWord 12 56
theorem init12_56 : initialOK (boxAt 12 56) (cachedGrid 12 56) base12_56 = true ∧
    basicTree 12 56 base12_56 = true := by
  have h : (initialOK (boxAt 12 56) (cachedGrid 12 56) base12_56 &&
      basicTree 12 56 base12_56) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_56 : Prepared 12 56 := Or.inr ⟨base12_56,init12_56⟩
def base12_57 : Nat := baseWord 12 57
theorem init12_57 : initialOK (boxAt 12 57) (cachedGrid 12 57) base12_57 = true ∧
    basicTree 12 57 base12_57 = true := by
  have h : (initialOK (boxAt 12 57) (cachedGrid 12 57) base12_57 &&
      basicTree 12 57 base12_57) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_57 : Prepared 12 57 := Or.inr ⟨base12_57,init12_57⟩
def base12_58 : Nat := baseWord 12 58
theorem init12_58 : initialOK (boxAt 12 58) (cachedGrid 12 58) base12_58 = true ∧
    basicTree 12 58 base12_58 = true := by
  have h : (initialOK (boxAt 12 58) (cachedGrid 12 58) base12_58 &&
      basicTree 12 58 base12_58) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_58 : Prepared 12 58 := Or.inr ⟨base12_58,init12_58⟩
def base12_59 : Nat := baseWord 12 59
theorem init12_59 : initialOK (boxAt 12 59) (cachedGrid 12 59) base12_59 = true ∧
    basicTree 12 59 base12_59 = true := by
  have h : (initialOK (boxAt 12 59) (cachedGrid 12 59) base12_59 &&
      basicTree 12 59 base12_59) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_59 : Prepared 12 59 := Or.inr ⟨base12_59,init12_59⟩
def base12_60 : Nat := baseWord 12 60
theorem init12_60 : initialOK (boxAt 12 60) (cachedGrid 12 60) base12_60 = true ∧
    basicTree 12 60 base12_60 = true := by
  have h : (initialOK (boxAt 12 60) (cachedGrid 12 60) base12_60 &&
      basicTree 12 60 base12_60) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_60 : Prepared 12 60 := Or.inr ⟨base12_60,init12_60⟩
def base12_61 : Nat := baseWord 12 61
theorem init12_61 : initialOK (boxAt 12 61) (cachedGrid 12 61) base12_61 = true ∧
    basicTree 12 61 base12_61 = true := by
  have h : (initialOK (boxAt 12 61) (cachedGrid 12 61) base12_61 &&
      basicTree 12 61 base12_61) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_61 : Prepared 12 61 := Or.inr ⟨base12_61,init12_61⟩
def base12_62 : Nat := baseWord 12 62
theorem init12_62 : initialOK (boxAt 12 62) (cachedGrid 12 62) base12_62 = true ∧
    basicTree 12 62 base12_62 = true := by
  have h : (initialOK (boxAt 12 62) (cachedGrid 12 62) base12_62 &&
      basicTree 12 62 base12_62) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_62 : Prepared 12 62 := Or.inr ⟨base12_62,init12_62⟩
def base12_63 : Nat := baseWord 12 63
theorem init12_63 : initialOK (boxAt 12 63) (cachedGrid 12 63) base12_63 = true ∧
    basicTree 12 63 base12_63 = true := by
  have h : (initialOK (boxAt 12 63) (cachedGrid 12 63) base12_63 &&
      basicTree 12 63 base12_63) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_63 : Prepared 12 63 := Or.inr ⟨base12_63,init12_63⟩

end Stage8Universal.D512
