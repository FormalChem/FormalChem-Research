import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base13_64 : Nat := baseWord 13 64
theorem init13_64 : initialOK (boxAt 13 64) (cachedGrid 13 64) base13_64 = true ∧
    basicTree 13 64 base13_64 = true := by
  have h : (initialOK (boxAt 13 64) (cachedGrid 13 64) base13_64 &&
      basicTree 13 64 base13_64) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_64 : Prepared 13 64 := Or.inr ⟨base13_64,init13_64⟩
def base13_65 : Nat := baseWord 13 65
theorem init13_65 : initialOK (boxAt 13 65) (cachedGrid 13 65) base13_65 = true ∧
    basicTree 13 65 base13_65 = true := by
  have h : (initialOK (boxAt 13 65) (cachedGrid 13 65) base13_65 &&
      basicTree 13 65 base13_65) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_65 : Prepared 13 65 := Or.inr ⟨base13_65,init13_65⟩
def base13_66 : Nat := baseWord 13 66
theorem init13_66 : initialOK (boxAt 13 66) (cachedGrid 13 66) base13_66 = true ∧
    basicTree 13 66 base13_66 = true := by
  have h : (initialOK (boxAt 13 66) (cachedGrid 13 66) base13_66 &&
      basicTree 13 66 base13_66) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_66 : Prepared 13 66 := Or.inr ⟨base13_66,init13_66⟩
def base13_67 : Nat := baseWord 13 67
theorem init13_67 : initialOK (boxAt 13 67) (cachedGrid 13 67) base13_67 = true ∧
    basicTree 13 67 base13_67 = true := by
  have h : (initialOK (boxAt 13 67) (cachedGrid 13 67) base13_67 &&
      basicTree 13 67 base13_67) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_67 : Prepared 13 67 := Or.inr ⟨base13_67,init13_67⟩
def base13_68 : Nat := baseWord 13 68
theorem init13_68 : initialOK (boxAt 13 68) (cachedGrid 13 68) base13_68 = true ∧
    basicTree 13 68 base13_68 = true := by
  have h : (initialOK (boxAt 13 68) (cachedGrid 13 68) base13_68 &&
      basicTree 13 68 base13_68) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_68 : Prepared 13 68 := Or.inr ⟨base13_68,init13_68⟩
def base13_69 : Nat := baseWord 13 69
theorem init13_69 : initialOK (boxAt 13 69) (cachedGrid 13 69) base13_69 = true ∧
    basicTree 13 69 base13_69 = true := by
  have h : (initialOK (boxAt 13 69) (cachedGrid 13 69) base13_69 &&
      basicTree 13 69 base13_69) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_69 : Prepared 13 69 := Or.inr ⟨base13_69,init13_69⟩
def base13_70 : Nat := baseWord 13 70
theorem init13_70 : initialOK (boxAt 13 70) (cachedGrid 13 70) base13_70 = true ∧
    basicTree 13 70 base13_70 = true := by
  have h : (initialOK (boxAt 13 70) (cachedGrid 13 70) base13_70 &&
      basicTree 13 70 base13_70) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_70 : Prepared 13 70 := Or.inr ⟨base13_70,init13_70⟩
def base13_71 : Nat := baseWord 13 71
theorem init13_71 : initialOK (boxAt 13 71) (cachedGrid 13 71) base13_71 = true ∧
    basicTree 13 71 base13_71 = true := by
  have h : (initialOK (boxAt 13 71) (cachedGrid 13 71) base13_71 &&
      basicTree 13 71 base13_71) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_71 : Prepared 13 71 := Or.inr ⟨base13_71,init13_71⟩
def base13_72 : Nat := baseWord 13 72
theorem init13_72 : initialOK (boxAt 13 72) (cachedGrid 13 72) base13_72 = true ∧
    basicTree 13 72 base13_72 = true := by
  have h : (initialOK (boxAt 13 72) (cachedGrid 13 72) base13_72 &&
      basicTree 13 72 base13_72) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_72 : Prepared 13 72 := Or.inr ⟨base13_72,init13_72⟩
def base13_73 : Nat := baseWord 13 73
theorem init13_73 : initialOK (boxAt 13 73) (cachedGrid 13 73) base13_73 = true ∧
    basicTree 13 73 base13_73 = true := by
  have h : (initialOK (boxAt 13 73) (cachedGrid 13 73) base13_73 &&
      basicTree 13 73 base13_73) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_73 : Prepared 13 73 := Or.inr ⟨base13_73,init13_73⟩
def base13_74 : Nat := baseWord 13 74
theorem init13_74 : initialOK (boxAt 13 74) (cachedGrid 13 74) base13_74 = true ∧
    basicTree 13 74 base13_74 = true := by
  have h : (initialOK (boxAt 13 74) (cachedGrid 13 74) base13_74 &&
      basicTree 13 74 base13_74) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_74 : Prepared 13 74 := Or.inr ⟨base13_74,init13_74⟩
def base13_75 : Nat := baseWord 13 75
theorem init13_75 : initialOK (boxAt 13 75) (cachedGrid 13 75) base13_75 = true ∧
    basicTree 13 75 base13_75 = true := by
  have h : (initialOK (boxAt 13 75) (cachedGrid 13 75) base13_75 &&
      basicTree 13 75 base13_75) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_75 : Prepared 13 75 := Or.inr ⟨base13_75,init13_75⟩
def base13_76 : Nat := baseWord 13 76
theorem init13_76 : initialOK (boxAt 13 76) (cachedGrid 13 76) base13_76 = true ∧
    basicTree 13 76 base13_76 = true := by
  have h : (initialOK (boxAt 13 76) (cachedGrid 13 76) base13_76 &&
      basicTree 13 76 base13_76) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_76 : Prepared 13 76 := Or.inr ⟨base13_76,init13_76⟩
def base13_77 : Nat := baseWord 13 77
theorem init13_77 : initialOK (boxAt 13 77) (cachedGrid 13 77) base13_77 = true ∧
    basicTree 13 77 base13_77 = true := by
  have h : (initialOK (boxAt 13 77) (cachedGrid 13 77) base13_77 &&
      basicTree 13 77 base13_77) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_77 : Prepared 13 77 := Or.inr ⟨base13_77,init13_77⟩
def base13_78 : Nat := baseWord 13 78
theorem init13_78 : initialOK (boxAt 13 78) (cachedGrid 13 78) base13_78 = true ∧
    basicTree 13 78 base13_78 = true := by
  have h : (initialOK (boxAt 13 78) (cachedGrid 13 78) base13_78 &&
      basicTree 13 78 base13_78) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_78 : Prepared 13 78 := Or.inr ⟨base13_78,init13_78⟩
def base13_79 : Nat := baseWord 13 79
theorem init13_79 : initialOK (boxAt 13 79) (cachedGrid 13 79) base13_79 = true ∧
    basicTree 13 79 base13_79 = true := by
  have h : (initialOK (boxAt 13 79) (cachedGrid 13 79) base13_79 &&
      basicTree 13 79 base13_79) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_79 : Prepared 13 79 := Or.inr ⟨base13_79,init13_79⟩

end Stage8Universal.D512
