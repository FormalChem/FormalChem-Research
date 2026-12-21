import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_48 : Nat := baseWord 0 48
theorem init0_48 : initialOK (boxAt 0 48) (cachedGrid 0 48) base0_48 = true ∧
    basicTree 0 48 base0_48 = true := by
  have h : (initialOK (boxAt 0 48) (cachedGrid 0 48) base0_48 &&
      basicTree 0 48 base0_48) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_48 : Prepared 0 48 := Or.inr ⟨base0_48,init0_48⟩
def base0_49 : Nat := baseWord 0 49
theorem init0_49 : initialOK (boxAt 0 49) (cachedGrid 0 49) base0_49 = true ∧
    basicTree 0 49 base0_49 = true := by
  have h : (initialOK (boxAt 0 49) (cachedGrid 0 49) base0_49 &&
      basicTree 0 49 base0_49) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_49 : Prepared 0 49 := Or.inr ⟨base0_49,init0_49⟩
def base0_50 : Nat := baseWord 0 50
theorem init0_50 : initialOK (boxAt 0 50) (cachedGrid 0 50) base0_50 = true ∧
    basicTree 0 50 base0_50 = true := by
  have h : (initialOK (boxAt 0 50) (cachedGrid 0 50) base0_50 &&
      basicTree 0 50 base0_50) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_50 : Prepared 0 50 := Or.inr ⟨base0_50,init0_50⟩
def base0_51 : Nat := baseWord 0 51
theorem init0_51 : initialOK (boxAt 0 51) (cachedGrid 0 51) base0_51 = true ∧
    basicTree 0 51 base0_51 = true := by
  have h : (initialOK (boxAt 0 51) (cachedGrid 0 51) base0_51 &&
      basicTree 0 51 base0_51) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_51 : Prepared 0 51 := Or.inr ⟨base0_51,init0_51⟩
def base0_52 : Nat := baseWord 0 52
theorem init0_52 : initialOK (boxAt 0 52) (cachedGrid 0 52) base0_52 = true ∧
    basicTree 0 52 base0_52 = true := by
  have h : (initialOK (boxAt 0 52) (cachedGrid 0 52) base0_52 &&
      basicTree 0 52 base0_52) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_52 : Prepared 0 52 := Or.inr ⟨base0_52,init0_52⟩
def base0_53 : Nat := baseWord 0 53
theorem init0_53 : initialOK (boxAt 0 53) (cachedGrid 0 53) base0_53 = true ∧
    basicTree 0 53 base0_53 = true := by
  have h : (initialOK (boxAt 0 53) (cachedGrid 0 53) base0_53 &&
      basicTree 0 53 base0_53) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_53 : Prepared 0 53 := Or.inr ⟨base0_53,init0_53⟩
def base0_54 : Nat := baseWord 0 54
theorem init0_54 : initialOK (boxAt 0 54) (cachedGrid 0 54) base0_54 = true ∧
    basicTree 0 54 base0_54 = true := by
  have h : (initialOK (boxAt 0 54) (cachedGrid 0 54) base0_54 &&
      basicTree 0 54 base0_54) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_54 : Prepared 0 54 := Or.inr ⟨base0_54,init0_54⟩
def base0_55 : Nat := baseWord 0 55
theorem init0_55 : initialOK (boxAt 0 55) (cachedGrid 0 55) base0_55 = true ∧
    basicTree 0 55 base0_55 = true := by
  have h : (initialOK (boxAt 0 55) (cachedGrid 0 55) base0_55 &&
      basicTree 0 55 base0_55) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_55 : Prepared 0 55 := Or.inr ⟨base0_55,init0_55⟩
def base0_56 : Nat := baseWord 0 56
theorem init0_56 : initialOK (boxAt 0 56) (cachedGrid 0 56) base0_56 = true ∧
    basicTree 0 56 base0_56 = true := by
  have h : (initialOK (boxAt 0 56) (cachedGrid 0 56) base0_56 &&
      basicTree 0 56 base0_56) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_56 : Prepared 0 56 := Or.inr ⟨base0_56,init0_56⟩
def base0_57 : Nat := baseWord 0 57
theorem init0_57 : initialOK (boxAt 0 57) (cachedGrid 0 57) base0_57 = true ∧
    basicTree 0 57 base0_57 = true := by
  have h : (initialOK (boxAt 0 57) (cachedGrid 0 57) base0_57 &&
      basicTree 0 57 base0_57) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_57 : Prepared 0 57 := Or.inr ⟨base0_57,init0_57⟩
def base0_58 : Nat := baseWord 0 58
theorem init0_58 : initialOK (boxAt 0 58) (cachedGrid 0 58) base0_58 = true ∧
    basicTree 0 58 base0_58 = true := by
  have h : (initialOK (boxAt 0 58) (cachedGrid 0 58) base0_58 &&
      basicTree 0 58 base0_58) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_58 : Prepared 0 58 := Or.inr ⟨base0_58,init0_58⟩
def base0_59 : Nat := baseWord 0 59
theorem init0_59 : initialOK (boxAt 0 59) (cachedGrid 0 59) base0_59 = true ∧
    basicTree 0 59 base0_59 = true := by
  have h : (initialOK (boxAt 0 59) (cachedGrid 0 59) base0_59 &&
      basicTree 0 59 base0_59) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_59 : Prepared 0 59 := Or.inr ⟨base0_59,init0_59⟩
def base0_60 : Nat := baseWord 0 60
theorem init0_60 : initialOK (boxAt 0 60) (cachedGrid 0 60) base0_60 = true ∧
    basicTree 0 60 base0_60 = true := by
  have h : (initialOK (boxAt 0 60) (cachedGrid 0 60) base0_60 &&
      basicTree 0 60 base0_60) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_60 : Prepared 0 60 := Or.inr ⟨base0_60,init0_60⟩
def base0_61 : Nat := baseWord 0 61
theorem init0_61 : initialOK (boxAt 0 61) (cachedGrid 0 61) base0_61 = true ∧
    basicTree 0 61 base0_61 = true := by
  have h : (initialOK (boxAt 0 61) (cachedGrid 0 61) base0_61 &&
      basicTree 0 61 base0_61) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_61 : Prepared 0 61 := Or.inr ⟨base0_61,init0_61⟩
def base0_62 : Nat := baseWord 0 62
theorem init0_62 : initialOK (boxAt 0 62) (cachedGrid 0 62) base0_62 = true ∧
    basicTree 0 62 base0_62 = true := by
  have h : (initialOK (boxAt 0 62) (cachedGrid 0 62) base0_62 &&
      basicTree 0 62 base0_62) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_62 : Prepared 0 62 := Or.inr ⟨base0_62,init0_62⟩
def base0_63 : Nat := baseWord 0 63
theorem init0_63 : initialOK (boxAt 0 63) (cachedGrid 0 63) base0_63 = true ∧
    basicTree 0 63 base0_63 = true := by
  have h : (initialOK (boxAt 0 63) (cachedGrid 0 63) base0_63 &&
      basicTree 0 63 base0_63) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_63 : Prepared 0 63 := Or.inr ⟨base0_63,init0_63⟩

end Stage8Universal.D512
