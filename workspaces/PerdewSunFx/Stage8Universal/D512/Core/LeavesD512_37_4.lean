import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base37_64 : Nat := baseWord 37 64
theorem init37_64 : initialOK (boxAt 37 64) (cachedGrid 37 64) base37_64 = true ∧
    basicTree 37 64 base37_64 = true := by
  have h : (initialOK (boxAt 37 64) (cachedGrid 37 64) base37_64 &&
      basicTree 37 64 base37_64) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_64 : Prepared 37 64 := Or.inr ⟨base37_64,init37_64⟩
def base37_65 : Nat := baseWord 37 65
theorem init37_65 : initialOK (boxAt 37 65) (cachedGrid 37 65) base37_65 = true ∧
    basicTree 37 65 base37_65 = true := by
  have h : (initialOK (boxAt 37 65) (cachedGrid 37 65) base37_65 &&
      basicTree 37 65 base37_65) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_65 : Prepared 37 65 := Or.inr ⟨base37_65,init37_65⟩
def base37_66 : Nat := baseWord 37 66
theorem init37_66 : initialOK (boxAt 37 66) (cachedGrid 37 66) base37_66 = true ∧
    basicTree 37 66 base37_66 = true := by
  have h : (initialOK (boxAt 37 66) (cachedGrid 37 66) base37_66 &&
      basicTree 37 66 base37_66) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_66 : Prepared 37 66 := Or.inr ⟨base37_66,init37_66⟩
def base37_67 : Nat := baseWord 37 67
theorem init37_67 : initialOK (boxAt 37 67) (cachedGrid 37 67) base37_67 = true ∧
    basicTree 37 67 base37_67 = true := by
  have h : (initialOK (boxAt 37 67) (cachedGrid 37 67) base37_67 &&
      basicTree 37 67 base37_67) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_67 : Prepared 37 67 := Or.inr ⟨base37_67,init37_67⟩
def base37_68 : Nat := baseWord 37 68
theorem init37_68 : initialOK (boxAt 37 68) (cachedGrid 37 68) base37_68 = true ∧
    basicTree 37 68 base37_68 = true := by
  have h : (initialOK (boxAt 37 68) (cachedGrid 37 68) base37_68 &&
      basicTree 37 68 base37_68) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_68 : Prepared 37 68 := Or.inr ⟨base37_68,init37_68⟩
def base37_69 : Nat := baseWord 37 69
theorem init37_69 : initialOK (boxAt 37 69) (cachedGrid 37 69) base37_69 = true ∧
    basicTree 37 69 base37_69 = true := by
  have h : (initialOK (boxAt 37 69) (cachedGrid 37 69) base37_69 &&
      basicTree 37 69 base37_69) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_69 : Prepared 37 69 := Or.inr ⟨base37_69,init37_69⟩
def base37_70 : Nat := baseWord 37 70
theorem init37_70 : initialOK (boxAt 37 70) (cachedGrid 37 70) base37_70 = true ∧
    basicTree 37 70 base37_70 = true := by
  have h : (initialOK (boxAt 37 70) (cachedGrid 37 70) base37_70 &&
      basicTree 37 70 base37_70) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_70 : Prepared 37 70 := Or.inr ⟨base37_70,init37_70⟩
def base37_71 : Nat := baseWord 37 71
theorem init37_71 : initialOK (boxAt 37 71) (cachedGrid 37 71) base37_71 = true ∧
    basicTree 37 71 base37_71 = true := by
  have h : (initialOK (boxAt 37 71) (cachedGrid 37 71) base37_71 &&
      basicTree 37 71 base37_71) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_71 : Prepared 37 71 := Or.inr ⟨base37_71,init37_71⟩
def base37_72 : Nat := baseWord 37 72
theorem init37_72 : initialOK (boxAt 37 72) (cachedGrid 37 72) base37_72 = true ∧
    basicTree 37 72 base37_72 = true := by
  have h : (initialOK (boxAt 37 72) (cachedGrid 37 72) base37_72 &&
      basicTree 37 72 base37_72) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_72 : Prepared 37 72 := Or.inr ⟨base37_72,init37_72⟩
def base37_73 : Nat := baseWord 37 73
theorem init37_73 : initialOK (boxAt 37 73) (cachedGrid 37 73) base37_73 = true ∧
    basicTree 37 73 base37_73 = true := by
  have h : (initialOK (boxAt 37 73) (cachedGrid 37 73) base37_73 &&
      basicTree 37 73 base37_73) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_73 : Prepared 37 73 := Or.inr ⟨base37_73,init37_73⟩
def base37_74 : Nat := baseWord 37 74
theorem init37_74 : initialOK (boxAt 37 74) (cachedGrid 37 74) base37_74 = true ∧
    basicTree 37 74 base37_74 = true := by
  have h : (initialOK (boxAt 37 74) (cachedGrid 37 74) base37_74 &&
      basicTree 37 74 base37_74) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_74 : Prepared 37 74 := Or.inr ⟨base37_74,init37_74⟩
def base37_75 : Nat := baseWord 37 75
theorem init37_75 : initialOK (boxAt 37 75) (cachedGrid 37 75) base37_75 = true ∧
    basicTree 37 75 base37_75 = true := by
  have h : (initialOK (boxAt 37 75) (cachedGrid 37 75) base37_75 &&
      basicTree 37 75 base37_75) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_75 : Prepared 37 75 := Or.inr ⟨base37_75,init37_75⟩
def base37_76 : Nat := baseWord 37 76
theorem init37_76 : initialOK (boxAt 37 76) (cachedGrid 37 76) base37_76 = true ∧
    basicTree 37 76 base37_76 = true := by
  have h : (initialOK (boxAt 37 76) (cachedGrid 37 76) base37_76 &&
      basicTree 37 76 base37_76) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_76 : Prepared 37 76 := Or.inr ⟨base37_76,init37_76⟩
def base37_77 : Nat := baseWord 37 77
theorem init37_77 : initialOK (boxAt 37 77) (cachedGrid 37 77) base37_77 = true ∧
    basicTree 37 77 base37_77 = true := by
  have h : (initialOK (boxAt 37 77) (cachedGrid 37 77) base37_77 &&
      basicTree 37 77 base37_77) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_77 : Prepared 37 77 := Or.inr ⟨base37_77,init37_77⟩
def base37_78 : Nat := baseWord 37 78
theorem init37_78 : initialOK (boxAt 37 78) (cachedGrid 37 78) base37_78 = true ∧
    basicTree 37 78 base37_78 = true := by
  have h : (initialOK (boxAt 37 78) (cachedGrid 37 78) base37_78 &&
      basicTree 37 78 base37_78) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_78 : Prepared 37 78 := Or.inr ⟨base37_78,init37_78⟩
def base37_79 : Nat := baseWord 37 79
theorem init37_79 : initialOK (boxAt 37 79) (cachedGrid 37 79) base37_79 = true ∧
    basicTree 37 79 base37_79 = true := by
  have h : (initialOK (boxAt 37 79) (cachedGrid 37 79) base37_79 &&
      basicTree 37 79 base37_79) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_79 : Prepared 37 79 := Or.inr ⟨base37_79,init37_79⟩

end Stage8Universal.D512
