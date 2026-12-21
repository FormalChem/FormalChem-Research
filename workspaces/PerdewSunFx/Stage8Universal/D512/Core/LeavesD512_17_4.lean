import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_64 : Nat := baseWord 17 64
theorem init17_64 : initialOK (boxAt 17 64) (cachedGrid 17 64) base17_64 = true ∧
    basicTree 17 64 base17_64 = true := by
  have h : (initialOK (boxAt 17 64) (cachedGrid 17 64) base17_64 &&
      basicTree 17 64 base17_64) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_64 : Prepared 17 64 := Or.inr ⟨base17_64,init17_64⟩
def base17_65 : Nat := baseWord 17 65
theorem init17_65 : initialOK (boxAt 17 65) (cachedGrid 17 65) base17_65 = true ∧
    basicTree 17 65 base17_65 = true := by
  have h : (initialOK (boxAt 17 65) (cachedGrid 17 65) base17_65 &&
      basicTree 17 65 base17_65) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_65 : Prepared 17 65 := Or.inr ⟨base17_65,init17_65⟩
def base17_66 : Nat := baseWord 17 66
theorem init17_66 : initialOK (boxAt 17 66) (cachedGrid 17 66) base17_66 = true ∧
    basicTree 17 66 base17_66 = true := by
  have h : (initialOK (boxAt 17 66) (cachedGrid 17 66) base17_66 &&
      basicTree 17 66 base17_66) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_66 : Prepared 17 66 := Or.inr ⟨base17_66,init17_66⟩
def base17_67 : Nat := baseWord 17 67
theorem init17_67 : initialOK (boxAt 17 67) (cachedGrid 17 67) base17_67 = true ∧
    basicTree 17 67 base17_67 = true := by
  have h : (initialOK (boxAt 17 67) (cachedGrid 17 67) base17_67 &&
      basicTree 17 67 base17_67) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_67 : Prepared 17 67 := Or.inr ⟨base17_67,init17_67⟩
def base17_68 : Nat := baseWord 17 68
theorem init17_68 : initialOK (boxAt 17 68) (cachedGrid 17 68) base17_68 = true ∧
    basicTree 17 68 base17_68 = true := by
  have h : (initialOK (boxAt 17 68) (cachedGrid 17 68) base17_68 &&
      basicTree 17 68 base17_68) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_68 : Prepared 17 68 := Or.inr ⟨base17_68,init17_68⟩
def base17_69 : Nat := baseWord 17 69
theorem init17_69 : initialOK (boxAt 17 69) (cachedGrid 17 69) base17_69 = true ∧
    basicTree 17 69 base17_69 = true := by
  have h : (initialOK (boxAt 17 69) (cachedGrid 17 69) base17_69 &&
      basicTree 17 69 base17_69) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_69 : Prepared 17 69 := Or.inr ⟨base17_69,init17_69⟩
def base17_70 : Nat := baseWord 17 70
theorem init17_70 : initialOK (boxAt 17 70) (cachedGrid 17 70) base17_70 = true ∧
    basicTree 17 70 base17_70 = true := by
  have h : (initialOK (boxAt 17 70) (cachedGrid 17 70) base17_70 &&
      basicTree 17 70 base17_70) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_70 : Prepared 17 70 := Or.inr ⟨base17_70,init17_70⟩
def base17_71 : Nat := baseWord 17 71
theorem init17_71 : initialOK (boxAt 17 71) (cachedGrid 17 71) base17_71 = true ∧
    basicTree 17 71 base17_71 = true := by
  have h : (initialOK (boxAt 17 71) (cachedGrid 17 71) base17_71 &&
      basicTree 17 71 base17_71) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_71 : Prepared 17 71 := Or.inr ⟨base17_71,init17_71⟩
def base17_72 : Nat := baseWord 17 72
theorem init17_72 : initialOK (boxAt 17 72) (cachedGrid 17 72) base17_72 = true ∧
    basicTree 17 72 base17_72 = true := by
  have h : (initialOK (boxAt 17 72) (cachedGrid 17 72) base17_72 &&
      basicTree 17 72 base17_72) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_72 : Prepared 17 72 := Or.inr ⟨base17_72,init17_72⟩
def base17_73 : Nat := baseWord 17 73
theorem init17_73 : initialOK (boxAt 17 73) (cachedGrid 17 73) base17_73 = true ∧
    basicTree 17 73 base17_73 = true := by
  have h : (initialOK (boxAt 17 73) (cachedGrid 17 73) base17_73 &&
      basicTree 17 73 base17_73) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_73 : Prepared 17 73 := Or.inr ⟨base17_73,init17_73⟩
def base17_74 : Nat := baseWord 17 74
theorem init17_74 : initialOK (boxAt 17 74) (cachedGrid 17 74) base17_74 = true ∧
    basicTree 17 74 base17_74 = true := by
  have h : (initialOK (boxAt 17 74) (cachedGrid 17 74) base17_74 &&
      basicTree 17 74 base17_74) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_74 : Prepared 17 74 := Or.inr ⟨base17_74,init17_74⟩
def base17_75 : Nat := baseWord 17 75
theorem init17_75 : initialOK (boxAt 17 75) (cachedGrid 17 75) base17_75 = true ∧
    basicTree 17 75 base17_75 = true := by
  have h : (initialOK (boxAt 17 75) (cachedGrid 17 75) base17_75 &&
      basicTree 17 75 base17_75) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_75 : Prepared 17 75 := Or.inr ⟨base17_75,init17_75⟩
def base17_76 : Nat := baseWord 17 76
theorem init17_76 : initialOK (boxAt 17 76) (cachedGrid 17 76) base17_76 = true ∧
    basicTree 17 76 base17_76 = true := by
  have h : (initialOK (boxAt 17 76) (cachedGrid 17 76) base17_76 &&
      basicTree 17 76 base17_76) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_76 : Prepared 17 76 := Or.inr ⟨base17_76,init17_76⟩
def base17_77 : Nat := baseWord 17 77
theorem init17_77 : initialOK (boxAt 17 77) (cachedGrid 17 77) base17_77 = true ∧
    basicTree 17 77 base17_77 = true := by
  have h : (initialOK (boxAt 17 77) (cachedGrid 17 77) base17_77 &&
      basicTree 17 77 base17_77) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_77 : Prepared 17 77 := Or.inr ⟨base17_77,init17_77⟩
def base17_78 : Nat := baseWord 17 78
theorem init17_78 : initialOK (boxAt 17 78) (cachedGrid 17 78) base17_78 = true ∧
    basicTree 17 78 base17_78 = true := by
  have h : (initialOK (boxAt 17 78) (cachedGrid 17 78) base17_78 &&
      basicTree 17 78 base17_78) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_78 : Prepared 17 78 := Or.inr ⟨base17_78,init17_78⟩
def base17_79 : Nat := baseWord 17 79
theorem init17_79 : initialOK (boxAt 17 79) (cachedGrid 17 79) base17_79 = true ∧
    basicTree 17 79 base17_79 = true := by
  have h : (initialOK (boxAt 17 79) (cachedGrid 17 79) base17_79 &&
      basicTree 17 79 base17_79) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_79 : Prepared 17 79 := Or.inr ⟨base17_79,init17_79⟩

end Stage8Universal.D512
