import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base25_48 : Nat := baseWord 25 48
theorem init25_48 : initialOK (boxAt 25 48) (cachedGrid 25 48) base25_48 = true ∧
    basicTree 25 48 base25_48 = true := by
  have h : (initialOK (boxAt 25 48) (cachedGrid 25 48) base25_48 &&
      basicTree 25 48 base25_48) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 48 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_48 : Prepared 25 48 := Or.inr ⟨base25_48,init25_48⟩
def base25_49 : Nat := baseWord 25 49
theorem init25_49 : initialOK (boxAt 25 49) (cachedGrid 25 49) base25_49 = true ∧
    basicTree 25 49 base25_49 = true := by
  have h : (initialOK (boxAt 25 49) (cachedGrid 25 49) base25_49 &&
      basicTree 25 49 base25_49) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 49 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_49 : Prepared 25 49 := Or.inr ⟨base25_49,init25_49⟩
def base25_50 : Nat := baseWord 25 50
theorem init25_50 : initialOK (boxAt 25 50) (cachedGrid 25 50) base25_50 = true ∧
    basicTree 25 50 base25_50 = true := by
  have h : (initialOK (boxAt 25 50) (cachedGrid 25 50) base25_50 &&
      basicTree 25 50 base25_50) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 50 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_50 : Prepared 25 50 := Or.inr ⟨base25_50,init25_50⟩
def base25_51 : Nat := baseWord 25 51
theorem init25_51 : initialOK (boxAt 25 51) (cachedGrid 25 51) base25_51 = true ∧
    basicTree 25 51 base25_51 = true := by
  have h : (initialOK (boxAt 25 51) (cachedGrid 25 51) base25_51 &&
      basicTree 25 51 base25_51) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 51 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_51 : Prepared 25 51 := Or.inr ⟨base25_51,init25_51⟩
def base25_52 : Nat := baseWord 25 52
theorem init25_52 : initialOK (boxAt 25 52) (cachedGrid 25 52) base25_52 = true ∧
    basicTree 25 52 base25_52 = true := by
  have h : (initialOK (boxAt 25 52) (cachedGrid 25 52) base25_52 &&
      basicTree 25 52 base25_52) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 52 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_52 : Prepared 25 52 := Or.inr ⟨base25_52,init25_52⟩
def base25_53 : Nat := baseWord 25 53
theorem init25_53 : initialOK (boxAt 25 53) (cachedGrid 25 53) base25_53 = true ∧
    basicTree 25 53 base25_53 = true := by
  have h : (initialOK (boxAt 25 53) (cachedGrid 25 53) base25_53 &&
      basicTree 25 53 base25_53) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 53 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_53 : Prepared 25 53 := Or.inr ⟨base25_53,init25_53⟩
def base25_54 : Nat := baseWord 25 54
theorem init25_54 : initialOK (boxAt 25 54) (cachedGrid 25 54) base25_54 = true ∧
    basicTree 25 54 base25_54 = true := by
  have h : (initialOK (boxAt 25 54) (cachedGrid 25 54) base25_54 &&
      basicTree 25 54 base25_54) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 54 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_54 : Prepared 25 54 := Or.inr ⟨base25_54,init25_54⟩
def base25_55 : Nat := baseWord 25 55
theorem init25_55 : initialOK (boxAt 25 55) (cachedGrid 25 55) base25_55 = true ∧
    basicTree 25 55 base25_55 = true := by
  have h : (initialOK (boxAt 25 55) (cachedGrid 25 55) base25_55 &&
      basicTree 25 55 base25_55) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 55 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_55 : Prepared 25 55 := Or.inr ⟨base25_55,init25_55⟩
def base25_56 : Nat := baseWord 25 56
theorem init25_56 : initialOK (boxAt 25 56) (cachedGrid 25 56) base25_56 = true ∧
    basicTree 25 56 base25_56 = true := by
  have h : (initialOK (boxAt 25 56) (cachedGrid 25 56) base25_56 &&
      basicTree 25 56 base25_56) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 56 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_56 : Prepared 25 56 := Or.inr ⟨base25_56,init25_56⟩
def base25_57 : Nat := baseWord 25 57
theorem init25_57 : initialOK (boxAt 25 57) (cachedGrid 25 57) base25_57 = true ∧
    basicTree 25 57 base25_57 = true := by
  have h : (initialOK (boxAt 25 57) (cachedGrid 25 57) base25_57 &&
      basicTree 25 57 base25_57) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 57 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_57 : Prepared 25 57 := Or.inr ⟨base25_57,init25_57⟩
def base25_58 : Nat := baseWord 25 58
theorem init25_58 : initialOK (boxAt 25 58) (cachedGrid 25 58) base25_58 = true ∧
    basicTree 25 58 base25_58 = true := by
  have h : (initialOK (boxAt 25 58) (cachedGrid 25 58) base25_58 &&
      basicTree 25 58 base25_58) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 58 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_58 : Prepared 25 58 := Or.inr ⟨base25_58,init25_58⟩
def base25_59 : Nat := baseWord 25 59
theorem init25_59 : initialOK (boxAt 25 59) (cachedGrid 25 59) base25_59 = true ∧
    basicTree 25 59 base25_59 = true := by
  have h : (initialOK (boxAt 25 59) (cachedGrid 25 59) base25_59 &&
      basicTree 25 59 base25_59) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 59 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_59 : Prepared 25 59 := Or.inr ⟨base25_59,init25_59⟩
def base25_60 : Nat := baseWord 25 60
theorem init25_60 : initialOK (boxAt 25 60) (cachedGrid 25 60) base25_60 = true ∧
    basicTree 25 60 base25_60 = true := by
  have h : (initialOK (boxAt 25 60) (cachedGrid 25 60) base25_60 &&
      basicTree 25 60 base25_60) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 60 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_60 : Prepared 25 60 := Or.inr ⟨base25_60,init25_60⟩
def base25_61 : Nat := baseWord 25 61
theorem init25_61 : initialOK (boxAt 25 61) (cachedGrid 25 61) base25_61 = true ∧
    basicTree 25 61 base25_61 = true := by
  have h : (initialOK (boxAt 25 61) (cachedGrid 25 61) base25_61 &&
      basicTree 25 61 base25_61) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 61 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_61 : Prepared 25 61 := Or.inr ⟨base25_61,init25_61⟩
def base25_62 : Nat := baseWord 25 62
theorem init25_62 : initialOK (boxAt 25 62) (cachedGrid 25 62) base25_62 = true ∧
    basicTree 25 62 base25_62 = true := by
  have h : (initialOK (boxAt 25 62) (cachedGrid 25 62) base25_62 &&
      basicTree 25 62 base25_62) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 62 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_62 : Prepared 25 62 := Or.inr ⟨base25_62,init25_62⟩
def base25_63 : Nat := baseWord 25 63
theorem init25_63 : initialOK (boxAt 25 63) (cachedGrid 25 63) base25_63 = true ∧
    basicTree 25 63 base25_63 = true := by
  have h : (initialOK (boxAt 25 63) (cachedGrid 25 63) base25_63 &&
      basicTree 25 63 base25_63) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 63 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_63 : Prepared 25 63 := Or.inr ⟨base25_63,init25_63⟩

end Stage8Universal.D512
