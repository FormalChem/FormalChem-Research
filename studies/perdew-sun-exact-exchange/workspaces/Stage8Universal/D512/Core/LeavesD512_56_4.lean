import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base56_64 : Nat := baseWord 56 64
theorem init56_64 : initialOK (boxAt 56 64) (cachedGrid 56 64) base56_64 = true ∧
    basicTree 56 64 base56_64 = true := by
  have h : (initialOK (boxAt 56 64) (cachedGrid 56 64) base56_64 &&
      basicTree 56 64 base56_64) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_64 : Prepared 56 64 := Or.inr ⟨base56_64,init56_64⟩
def base56_65 : Nat := baseWord 56 65
theorem init56_65 : initialOK (boxAt 56 65) (cachedGrid 56 65) base56_65 = true ∧
    basicTree 56 65 base56_65 = true := by
  have h : (initialOK (boxAt 56 65) (cachedGrid 56 65) base56_65 &&
      basicTree 56 65 base56_65) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_65 : Prepared 56 65 := Or.inr ⟨base56_65,init56_65⟩
def base56_66 : Nat := baseWord 56 66
theorem init56_66 : initialOK (boxAt 56 66) (cachedGrid 56 66) base56_66 = true ∧
    basicTree 56 66 base56_66 = true := by
  have h : (initialOK (boxAt 56 66) (cachedGrid 56 66) base56_66 &&
      basicTree 56 66 base56_66) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_66 : Prepared 56 66 := Or.inr ⟨base56_66,init56_66⟩
def base56_67 : Nat := baseWord 56 67
theorem init56_67 : initialOK (boxAt 56 67) (cachedGrid 56 67) base56_67 = true ∧
    basicTree 56 67 base56_67 = true := by
  have h : (initialOK (boxAt 56 67) (cachedGrid 56 67) base56_67 &&
      basicTree 56 67 base56_67) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_67 : Prepared 56 67 := Or.inr ⟨base56_67,init56_67⟩
def base56_68 : Nat := baseWord 56 68
theorem init56_68 : initialOK (boxAt 56 68) (cachedGrid 56 68) base56_68 = true ∧
    basicTree 56 68 base56_68 = true := by
  have h : (initialOK (boxAt 56 68) (cachedGrid 56 68) base56_68 &&
      basicTree 56 68 base56_68) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_68 : Prepared 56 68 := Or.inr ⟨base56_68,init56_68⟩
def base56_69 : Nat := baseWord 56 69
theorem init56_69 : initialOK (boxAt 56 69) (cachedGrid 56 69) base56_69 = true ∧
    basicTree 56 69 base56_69 = true := by
  have h : (initialOK (boxAt 56 69) (cachedGrid 56 69) base56_69 &&
      basicTree 56 69 base56_69) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_69 : Prepared 56 69 := Or.inr ⟨base56_69,init56_69⟩
def base56_70 : Nat := baseWord 56 70
theorem init56_70 : initialOK (boxAt 56 70) (cachedGrid 56 70) base56_70 = true ∧
    basicTree 56 70 base56_70 = true := by
  have h : (initialOK (boxAt 56 70) (cachedGrid 56 70) base56_70 &&
      basicTree 56 70 base56_70) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_70 : Prepared 56 70 := Or.inr ⟨base56_70,init56_70⟩
def base56_71 : Nat := baseWord 56 71
theorem init56_71 : initialOK (boxAt 56 71) (cachedGrid 56 71) base56_71 = true ∧
    basicTree 56 71 base56_71 = true := by
  have h : (initialOK (boxAt 56 71) (cachedGrid 56 71) base56_71 &&
      basicTree 56 71 base56_71) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_71 : Prepared 56 71 := Or.inr ⟨base56_71,init56_71⟩
def base56_72 : Nat := baseWord 56 72
theorem init56_72 : initialOK (boxAt 56 72) (cachedGrid 56 72) base56_72 = true ∧
    basicTree 56 72 base56_72 = true := by
  have h : (initialOK (boxAt 56 72) (cachedGrid 56 72) base56_72 &&
      basicTree 56 72 base56_72) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_72 : Prepared 56 72 := Or.inr ⟨base56_72,init56_72⟩
def base56_73 : Nat := baseWord 56 73
theorem init56_73 : initialOK (boxAt 56 73) (cachedGrid 56 73) base56_73 = true ∧
    basicTree 56 73 base56_73 = true := by
  have h : (initialOK (boxAt 56 73) (cachedGrid 56 73) base56_73 &&
      basicTree 56 73 base56_73) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_73 : Prepared 56 73 := Or.inr ⟨base56_73,init56_73⟩
def base56_74 : Nat := baseWord 56 74
theorem init56_74 : initialOK (boxAt 56 74) (cachedGrid 56 74) base56_74 = true ∧
    basicTree 56 74 base56_74 = true := by
  have h : (initialOK (boxAt 56 74) (cachedGrid 56 74) base56_74 &&
      basicTree 56 74 base56_74) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_74 : Prepared 56 74 := Or.inr ⟨base56_74,init56_74⟩
def base56_75 : Nat := baseWord 56 75
theorem init56_75 : initialOK (boxAt 56 75) (cachedGrid 56 75) base56_75 = true ∧
    basicTree 56 75 base56_75 = true := by
  have h : (initialOK (boxAt 56 75) (cachedGrid 56 75) base56_75 &&
      basicTree 56 75 base56_75) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_75 : Prepared 56 75 := Or.inr ⟨base56_75,init56_75⟩
def base56_76 : Nat := baseWord 56 76
theorem init56_76 : initialOK (boxAt 56 76) (cachedGrid 56 76) base56_76 = true ∧
    basicTree 56 76 base56_76 = true := by
  have h : (initialOK (boxAt 56 76) (cachedGrid 56 76) base56_76 &&
      basicTree 56 76 base56_76) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_76 : Prepared 56 76 := Or.inr ⟨base56_76,init56_76⟩
def base56_77 : Nat := baseWord 56 77
theorem init56_77 : initialOK (boxAt 56 77) (cachedGrid 56 77) base56_77 = true ∧
    basicTree 56 77 base56_77 = true := by
  have h : (initialOK (boxAt 56 77) (cachedGrid 56 77) base56_77 &&
      basicTree 56 77 base56_77) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_77 : Prepared 56 77 := Or.inr ⟨base56_77,init56_77⟩
def base56_78 : Nat := baseWord 56 78
theorem init56_78 : initialOK (boxAt 56 78) (cachedGrid 56 78) base56_78 = true ∧
    basicTree 56 78 base56_78 = true := by
  have h : (initialOK (boxAt 56 78) (cachedGrid 56 78) base56_78 &&
      basicTree 56 78 base56_78) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_78 : Prepared 56 78 := Or.inr ⟨base56_78,init56_78⟩
def base56_79 : Nat := baseWord 56 79
theorem init56_79 : initialOK (boxAt 56 79) (cachedGrid 56 79) base56_79 = true ∧
    basicTree 56 79 base56_79 = true := by
  have h : (initialOK (boxAt 56 79) (cachedGrid 56 79) base56_79 &&
      basicTree 56 79 base56_79) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_79 : Prepared 56 79 := Or.inr ⟨base56_79,init56_79⟩

end Stage8Universal.D512
