import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base49_48 : Nat := baseWord 49 48
theorem init49_48 : initialOK (boxAt 49 48) (cachedGrid 49 48) base49_48 = true ∧
    basicTree 49 48 base49_48 = true := by
  have h : (initialOK (boxAt 49 48) (cachedGrid 49 48) base49_48 &&
      basicTree 49 48 base49_48) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_48 : Prepared 49 48 := Or.inr ⟨base49_48,init49_48⟩
def base49_49 : Nat := baseWord 49 49
theorem init49_49 : initialOK (boxAt 49 49) (cachedGrid 49 49) base49_49 = true ∧
    basicTree 49 49 base49_49 = true := by
  have h : (initialOK (boxAt 49 49) (cachedGrid 49 49) base49_49 &&
      basicTree 49 49 base49_49) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_49 : Prepared 49 49 := Or.inr ⟨base49_49,init49_49⟩
def base49_50 : Nat := baseWord 49 50
theorem init49_50 : initialOK (boxAt 49 50) (cachedGrid 49 50) base49_50 = true ∧
    basicTree 49 50 base49_50 = true := by
  have h : (initialOK (boxAt 49 50) (cachedGrid 49 50) base49_50 &&
      basicTree 49 50 base49_50) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_50 : Prepared 49 50 := Or.inr ⟨base49_50,init49_50⟩
def base49_51 : Nat := baseWord 49 51
theorem init49_51 : initialOK (boxAt 49 51) (cachedGrid 49 51) base49_51 = true ∧
    basicTree 49 51 base49_51 = true := by
  have h : (initialOK (boxAt 49 51) (cachedGrid 49 51) base49_51 &&
      basicTree 49 51 base49_51) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_51 : Prepared 49 51 := Or.inr ⟨base49_51,init49_51⟩
def base49_52 : Nat := baseWord 49 52
theorem init49_52 : initialOK (boxAt 49 52) (cachedGrid 49 52) base49_52 = true ∧
    basicTree 49 52 base49_52 = true := by
  have h : (initialOK (boxAt 49 52) (cachedGrid 49 52) base49_52 &&
      basicTree 49 52 base49_52) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_52 : Prepared 49 52 := Or.inr ⟨base49_52,init49_52⟩
def base49_53 : Nat := baseWord 49 53
theorem init49_53 : initialOK (boxAt 49 53) (cachedGrid 49 53) base49_53 = true ∧
    basicTree 49 53 base49_53 = true := by
  have h : (initialOK (boxAt 49 53) (cachedGrid 49 53) base49_53 &&
      basicTree 49 53 base49_53) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_53 : Prepared 49 53 := Or.inr ⟨base49_53,init49_53⟩
def base49_54 : Nat := baseWord 49 54
theorem init49_54 : initialOK (boxAt 49 54) (cachedGrid 49 54) base49_54 = true ∧
    basicTree 49 54 base49_54 = true := by
  have h : (initialOK (boxAt 49 54) (cachedGrid 49 54) base49_54 &&
      basicTree 49 54 base49_54) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_54 : Prepared 49 54 := Or.inr ⟨base49_54,init49_54⟩
def base49_55 : Nat := baseWord 49 55
theorem init49_55 : initialOK (boxAt 49 55) (cachedGrid 49 55) base49_55 = true ∧
    basicTree 49 55 base49_55 = true := by
  have h : (initialOK (boxAt 49 55) (cachedGrid 49 55) base49_55 &&
      basicTree 49 55 base49_55) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_55 : Prepared 49 55 := Or.inr ⟨base49_55,init49_55⟩
def base49_56 : Nat := baseWord 49 56
theorem init49_56 : initialOK (boxAt 49 56) (cachedGrid 49 56) base49_56 = true ∧
    basicTree 49 56 base49_56 = true := by
  have h : (initialOK (boxAt 49 56) (cachedGrid 49 56) base49_56 &&
      basicTree 49 56 base49_56) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_56 : Prepared 49 56 := Or.inr ⟨base49_56,init49_56⟩
def base49_57 : Nat := baseWord 49 57
theorem init49_57 : initialOK (boxAt 49 57) (cachedGrid 49 57) base49_57 = true ∧
    basicTree 49 57 base49_57 = true := by
  have h : (initialOK (boxAt 49 57) (cachedGrid 49 57) base49_57 &&
      basicTree 49 57 base49_57) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_57 : Prepared 49 57 := Or.inr ⟨base49_57,init49_57⟩
def base49_58 : Nat := baseWord 49 58
theorem init49_58 : initialOK (boxAt 49 58) (cachedGrid 49 58) base49_58 = true ∧
    basicTree 49 58 base49_58 = true := by
  have h : (initialOK (boxAt 49 58) (cachedGrid 49 58) base49_58 &&
      basicTree 49 58 base49_58) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_58 : Prepared 49 58 := Or.inr ⟨base49_58,init49_58⟩
def base49_59 : Nat := baseWord 49 59
theorem init49_59 : initialOK (boxAt 49 59) (cachedGrid 49 59) base49_59 = true ∧
    basicTree 49 59 base49_59 = true := by
  have h : (initialOK (boxAt 49 59) (cachedGrid 49 59) base49_59 &&
      basicTree 49 59 base49_59) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_59 : Prepared 49 59 := Or.inr ⟨base49_59,init49_59⟩
def base49_60 : Nat := baseWord 49 60
theorem init49_60 : initialOK (boxAt 49 60) (cachedGrid 49 60) base49_60 = true ∧
    basicTree 49 60 base49_60 = true := by
  have h : (initialOK (boxAt 49 60) (cachedGrid 49 60) base49_60 &&
      basicTree 49 60 base49_60) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_60 : Prepared 49 60 := Or.inr ⟨base49_60,init49_60⟩
def base49_61 : Nat := baseWord 49 61
theorem init49_61 : initialOK (boxAt 49 61) (cachedGrid 49 61) base49_61 = true ∧
    basicTree 49 61 base49_61 = true := by
  have h : (initialOK (boxAt 49 61) (cachedGrid 49 61) base49_61 &&
      basicTree 49 61 base49_61) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_61 : Prepared 49 61 := Or.inr ⟨base49_61,init49_61⟩
def base49_62 : Nat := baseWord 49 62
theorem init49_62 : initialOK (boxAt 49 62) (cachedGrid 49 62) base49_62 = true ∧
    basicTree 49 62 base49_62 = true := by
  have h : (initialOK (boxAt 49 62) (cachedGrid 49 62) base49_62 &&
      basicTree 49 62 base49_62) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_62 : Prepared 49 62 := Or.inr ⟨base49_62,init49_62⟩
def base49_63 : Nat := baseWord 49 63
theorem init49_63 : initialOK (boxAt 49 63) (cachedGrid 49 63) base49_63 = true ∧
    basicTree 49 63 base49_63 = true := by
  have h : (initialOK (boxAt 49 63) (cachedGrid 49 63) base49_63 &&
      basicTree 49 63 base49_63) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_63 : Prepared 49 63 := Or.inr ⟨base49_63,init49_63⟩

end Stage8Universal.D512
