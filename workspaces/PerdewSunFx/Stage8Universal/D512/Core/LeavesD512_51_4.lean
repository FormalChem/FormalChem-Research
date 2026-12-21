import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base51_64 : Nat := baseWord 51 64
theorem init51_64 : initialOK (boxAt 51 64) (cachedGrid 51 64) base51_64 = true ∧
    basicTree 51 64 base51_64 = true := by
  have h : (initialOK (boxAt 51 64) (cachedGrid 51 64) base51_64 &&
      basicTree 51 64 base51_64) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_64 : Prepared 51 64 := Or.inr ⟨base51_64,init51_64⟩
def base51_65 : Nat := baseWord 51 65
theorem init51_65 : initialOK (boxAt 51 65) (cachedGrid 51 65) base51_65 = true ∧
    basicTree 51 65 base51_65 = true := by
  have h : (initialOK (boxAt 51 65) (cachedGrid 51 65) base51_65 &&
      basicTree 51 65 base51_65) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_65 : Prepared 51 65 := Or.inr ⟨base51_65,init51_65⟩
def base51_66 : Nat := baseWord 51 66
theorem init51_66 : initialOK (boxAt 51 66) (cachedGrid 51 66) base51_66 = true ∧
    basicTree 51 66 base51_66 = true := by
  have h : (initialOK (boxAt 51 66) (cachedGrid 51 66) base51_66 &&
      basicTree 51 66 base51_66) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_66 : Prepared 51 66 := Or.inr ⟨base51_66,init51_66⟩
def base51_67 : Nat := baseWord 51 67
theorem init51_67 : initialOK (boxAt 51 67) (cachedGrid 51 67) base51_67 = true ∧
    basicTree 51 67 base51_67 = true := by
  have h : (initialOK (boxAt 51 67) (cachedGrid 51 67) base51_67 &&
      basicTree 51 67 base51_67) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_67 : Prepared 51 67 := Or.inr ⟨base51_67,init51_67⟩
def base51_68 : Nat := baseWord 51 68
theorem init51_68 : initialOK (boxAt 51 68) (cachedGrid 51 68) base51_68 = true ∧
    basicTree 51 68 base51_68 = true := by
  have h : (initialOK (boxAt 51 68) (cachedGrid 51 68) base51_68 &&
      basicTree 51 68 base51_68) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_68 : Prepared 51 68 := Or.inr ⟨base51_68,init51_68⟩
def base51_69 : Nat := baseWord 51 69
theorem init51_69 : initialOK (boxAt 51 69) (cachedGrid 51 69) base51_69 = true ∧
    basicTree 51 69 base51_69 = true := by
  have h : (initialOK (boxAt 51 69) (cachedGrid 51 69) base51_69 &&
      basicTree 51 69 base51_69) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_69 : Prepared 51 69 := Or.inr ⟨base51_69,init51_69⟩
def base51_70 : Nat := baseWord 51 70
theorem init51_70 : initialOK (boxAt 51 70) (cachedGrid 51 70) base51_70 = true ∧
    basicTree 51 70 base51_70 = true := by
  have h : (initialOK (boxAt 51 70) (cachedGrid 51 70) base51_70 &&
      basicTree 51 70 base51_70) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_70 : Prepared 51 70 := Or.inr ⟨base51_70,init51_70⟩
def base51_71 : Nat := baseWord 51 71
theorem init51_71 : initialOK (boxAt 51 71) (cachedGrid 51 71) base51_71 = true ∧
    basicTree 51 71 base51_71 = true := by
  have h : (initialOK (boxAt 51 71) (cachedGrid 51 71) base51_71 &&
      basicTree 51 71 base51_71) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_71 : Prepared 51 71 := Or.inr ⟨base51_71,init51_71⟩
def base51_72 : Nat := baseWord 51 72
theorem init51_72 : initialOK (boxAt 51 72) (cachedGrid 51 72) base51_72 = true ∧
    basicTree 51 72 base51_72 = true := by
  have h : (initialOK (boxAt 51 72) (cachedGrid 51 72) base51_72 &&
      basicTree 51 72 base51_72) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_72 : Prepared 51 72 := Or.inr ⟨base51_72,init51_72⟩
def base51_73 : Nat := baseWord 51 73
theorem init51_73 : initialOK (boxAt 51 73) (cachedGrid 51 73) base51_73 = true ∧
    basicTree 51 73 base51_73 = true := by
  have h : (initialOK (boxAt 51 73) (cachedGrid 51 73) base51_73 &&
      basicTree 51 73 base51_73) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_73 : Prepared 51 73 := Or.inr ⟨base51_73,init51_73⟩
def base51_74 : Nat := baseWord 51 74
theorem init51_74 : initialOK (boxAt 51 74) (cachedGrid 51 74) base51_74 = true ∧
    basicTree 51 74 base51_74 = true := by
  have h : (initialOK (boxAt 51 74) (cachedGrid 51 74) base51_74 &&
      basicTree 51 74 base51_74) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_74 : Prepared 51 74 := Or.inr ⟨base51_74,init51_74⟩
def base51_75 : Nat := baseWord 51 75
theorem init51_75 : initialOK (boxAt 51 75) (cachedGrid 51 75) base51_75 = true ∧
    basicTree 51 75 base51_75 = true := by
  have h : (initialOK (boxAt 51 75) (cachedGrid 51 75) base51_75 &&
      basicTree 51 75 base51_75) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_75 : Prepared 51 75 := Or.inr ⟨base51_75,init51_75⟩
def base51_76 : Nat := baseWord 51 76
theorem init51_76 : initialOK (boxAt 51 76) (cachedGrid 51 76) base51_76 = true ∧
    basicTree 51 76 base51_76 = true := by
  have h : (initialOK (boxAt 51 76) (cachedGrid 51 76) base51_76 &&
      basicTree 51 76 base51_76) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_76 : Prepared 51 76 := Or.inr ⟨base51_76,init51_76⟩
def base51_77 : Nat := baseWord 51 77
theorem init51_77 : initialOK (boxAt 51 77) (cachedGrid 51 77) base51_77 = true ∧
    basicTree 51 77 base51_77 = true := by
  have h : (initialOK (boxAt 51 77) (cachedGrid 51 77) base51_77 &&
      basicTree 51 77 base51_77) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_77 : Prepared 51 77 := Or.inr ⟨base51_77,init51_77⟩
def base51_78 : Nat := baseWord 51 78
theorem init51_78 : initialOK (boxAt 51 78) (cachedGrid 51 78) base51_78 = true ∧
    basicTree 51 78 base51_78 = true := by
  have h : (initialOK (boxAt 51 78) (cachedGrid 51 78) base51_78 &&
      basicTree 51 78 base51_78) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_78 : Prepared 51 78 := Or.inr ⟨base51_78,init51_78⟩
def base51_79 : Nat := baseWord 51 79
theorem init51_79 : initialOK (boxAt 51 79) (cachedGrid 51 79) base51_79 = true ∧
    basicTree 51 79 base51_79 = true := by
  have h : (initialOK (boxAt 51 79) (cachedGrid 51 79) base51_79 &&
      basicTree 51 79 base51_79) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_79 : Prepared 51 79 := Or.inr ⟨base51_79,init51_79⟩

end Stage8Universal.D512
