import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base59_64 : Nat := baseWord 59 64
theorem init59_64 : initialOK (boxAt 59 64) (cachedGrid 59 64) base59_64 = true ∧
    basicTree 59 64 base59_64 = true := by
  have h : (initialOK (boxAt 59 64) (cachedGrid 59 64) base59_64 &&
      basicTree 59 64 base59_64) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_64 : Prepared 59 64 := Or.inr ⟨base59_64,init59_64⟩
def base59_65 : Nat := baseWord 59 65
theorem init59_65 : initialOK (boxAt 59 65) (cachedGrid 59 65) base59_65 = true ∧
    basicTree 59 65 base59_65 = true := by
  have h : (initialOK (boxAt 59 65) (cachedGrid 59 65) base59_65 &&
      basicTree 59 65 base59_65) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_65 : Prepared 59 65 := Or.inr ⟨base59_65,init59_65⟩
def base59_66 : Nat := baseWord 59 66
theorem init59_66 : initialOK (boxAt 59 66) (cachedGrid 59 66) base59_66 = true ∧
    basicTree 59 66 base59_66 = true := by
  have h : (initialOK (boxAt 59 66) (cachedGrid 59 66) base59_66 &&
      basicTree 59 66 base59_66) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_66 : Prepared 59 66 := Or.inr ⟨base59_66,init59_66⟩
def base59_67 : Nat := baseWord 59 67
theorem init59_67 : initialOK (boxAt 59 67) (cachedGrid 59 67) base59_67 = true ∧
    basicTree 59 67 base59_67 = true := by
  have h : (initialOK (boxAt 59 67) (cachedGrid 59 67) base59_67 &&
      basicTree 59 67 base59_67) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_67 : Prepared 59 67 := Or.inr ⟨base59_67,init59_67⟩
def base59_68 : Nat := baseWord 59 68
theorem init59_68 : initialOK (boxAt 59 68) (cachedGrid 59 68) base59_68 = true ∧
    basicTree 59 68 base59_68 = true := by
  have h : (initialOK (boxAt 59 68) (cachedGrid 59 68) base59_68 &&
      basicTree 59 68 base59_68) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_68 : Prepared 59 68 := Or.inr ⟨base59_68,init59_68⟩
def base59_69 : Nat := baseWord 59 69
theorem init59_69 : initialOK (boxAt 59 69) (cachedGrid 59 69) base59_69 = true ∧
    basicTree 59 69 base59_69 = true := by
  have h : (initialOK (boxAt 59 69) (cachedGrid 59 69) base59_69 &&
      basicTree 59 69 base59_69) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_69 : Prepared 59 69 := Or.inr ⟨base59_69,init59_69⟩
def base59_70 : Nat := baseWord 59 70
theorem init59_70 : initialOK (boxAt 59 70) (cachedGrid 59 70) base59_70 = true ∧
    basicTree 59 70 base59_70 = true := by
  have h : (initialOK (boxAt 59 70) (cachedGrid 59 70) base59_70 &&
      basicTree 59 70 base59_70) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_70 : Prepared 59 70 := Or.inr ⟨base59_70,init59_70⟩
def base59_71 : Nat := baseWord 59 71
theorem init59_71 : initialOK (boxAt 59 71) (cachedGrid 59 71) base59_71 = true ∧
    basicTree 59 71 base59_71 = true := by
  have h : (initialOK (boxAt 59 71) (cachedGrid 59 71) base59_71 &&
      basicTree 59 71 base59_71) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_71 : Prepared 59 71 := Or.inr ⟨base59_71,init59_71⟩
def base59_72 : Nat := baseWord 59 72
theorem init59_72 : initialOK (boxAt 59 72) (cachedGrid 59 72) base59_72 = true ∧
    basicTree 59 72 base59_72 = true := by
  have h : (initialOK (boxAt 59 72) (cachedGrid 59 72) base59_72 &&
      basicTree 59 72 base59_72) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_72 : Prepared 59 72 := Or.inr ⟨base59_72,init59_72⟩
def base59_73 : Nat := baseWord 59 73
theorem init59_73 : initialOK (boxAt 59 73) (cachedGrid 59 73) base59_73 = true ∧
    basicTree 59 73 base59_73 = true := by
  have h : (initialOK (boxAt 59 73) (cachedGrid 59 73) base59_73 &&
      basicTree 59 73 base59_73) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_73 : Prepared 59 73 := Or.inr ⟨base59_73,init59_73⟩
def base59_74 : Nat := baseWord 59 74
theorem init59_74 : initialOK (boxAt 59 74) (cachedGrid 59 74) base59_74 = true ∧
    basicTree 59 74 base59_74 = true := by
  have h : (initialOK (boxAt 59 74) (cachedGrid 59 74) base59_74 &&
      basicTree 59 74 base59_74) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_74 : Prepared 59 74 := Or.inr ⟨base59_74,init59_74⟩
def base59_75 : Nat := baseWord 59 75
theorem init59_75 : initialOK (boxAt 59 75) (cachedGrid 59 75) base59_75 = true ∧
    basicTree 59 75 base59_75 = true := by
  have h : (initialOK (boxAt 59 75) (cachedGrid 59 75) base59_75 &&
      basicTree 59 75 base59_75) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_75 : Prepared 59 75 := Or.inr ⟨base59_75,init59_75⟩
def base59_76 : Nat := baseWord 59 76
theorem init59_76 : initialOK (boxAt 59 76) (cachedGrid 59 76) base59_76 = true ∧
    basicTree 59 76 base59_76 = true := by
  have h : (initialOK (boxAt 59 76) (cachedGrid 59 76) base59_76 &&
      basicTree 59 76 base59_76) = true := by
    rw [basicTree, treeAt_row 59 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep59_76 : Prepared 59 76 := Or.inr ⟨base59_76,init59_76⟩
theorem prep59_77 : Prepared 59 77 := Or.inl (by decide +kernel)
theorem prep59_78 : Prepared 59 78 := Or.inl (by decide +kernel)
theorem prep59_79 : Prepared 59 79 := Or.inl (by decide +kernel)

end Stage8Universal.D512
