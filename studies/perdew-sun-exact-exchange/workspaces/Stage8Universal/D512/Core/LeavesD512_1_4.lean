import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_64 : Nat := baseWord 1 64
theorem init1_64 : initialOK (boxAt 1 64) (cachedGrid 1 64) base1_64 = true ∧
    basicTree 1 64 base1_64 = true := by
  have h : (initialOK (boxAt 1 64) (cachedGrid 1 64) base1_64 &&
      basicTree 1 64 base1_64) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_64 : Prepared 1 64 := Or.inr ⟨base1_64,init1_64⟩
def base1_65 : Nat := baseWord 1 65
theorem init1_65 : initialOK (boxAt 1 65) (cachedGrid 1 65) base1_65 = true ∧
    basicTree 1 65 base1_65 = true := by
  have h : (initialOK (boxAt 1 65) (cachedGrid 1 65) base1_65 &&
      basicTree 1 65 base1_65) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_65 : Prepared 1 65 := Or.inr ⟨base1_65,init1_65⟩
def base1_66 : Nat := baseWord 1 66
theorem init1_66 : initialOK (boxAt 1 66) (cachedGrid 1 66) base1_66 = true ∧
    basicTree 1 66 base1_66 = true := by
  have h : (initialOK (boxAt 1 66) (cachedGrid 1 66) base1_66 &&
      basicTree 1 66 base1_66) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_66 : Prepared 1 66 := Or.inr ⟨base1_66,init1_66⟩
def base1_67 : Nat := baseWord 1 67
theorem init1_67 : initialOK (boxAt 1 67) (cachedGrid 1 67) base1_67 = true ∧
    basicTree 1 67 base1_67 = true := by
  have h : (initialOK (boxAt 1 67) (cachedGrid 1 67) base1_67 &&
      basicTree 1 67 base1_67) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_67 : Prepared 1 67 := Or.inr ⟨base1_67,init1_67⟩
def base1_68 : Nat := baseWord 1 68
theorem init1_68 : initialOK (boxAt 1 68) (cachedGrid 1 68) base1_68 = true ∧
    basicTree 1 68 base1_68 = true := by
  have h : (initialOK (boxAt 1 68) (cachedGrid 1 68) base1_68 &&
      basicTree 1 68 base1_68) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_68 : Prepared 1 68 := Or.inr ⟨base1_68,init1_68⟩
def base1_69 : Nat := baseWord 1 69
theorem init1_69 : initialOK (boxAt 1 69) (cachedGrid 1 69) base1_69 = true ∧
    basicTree 1 69 base1_69 = true := by
  have h : (initialOK (boxAt 1 69) (cachedGrid 1 69) base1_69 &&
      basicTree 1 69 base1_69) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_69 : Prepared 1 69 := Or.inr ⟨base1_69,init1_69⟩
def base1_70 : Nat := baseWord 1 70
theorem init1_70 : initialOK (boxAt 1 70) (cachedGrid 1 70) base1_70 = true ∧
    basicTree 1 70 base1_70 = true := by
  have h : (initialOK (boxAt 1 70) (cachedGrid 1 70) base1_70 &&
      basicTree 1 70 base1_70) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_70 : Prepared 1 70 := Or.inr ⟨base1_70,init1_70⟩
def base1_71 : Nat := baseWord 1 71
theorem init1_71 : initialOK (boxAt 1 71) (cachedGrid 1 71) base1_71 = true ∧
    basicTree 1 71 base1_71 = true := by
  have h : (initialOK (boxAt 1 71) (cachedGrid 1 71) base1_71 &&
      basicTree 1 71 base1_71) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_71 : Prepared 1 71 := Or.inr ⟨base1_71,init1_71⟩
def base1_72 : Nat := baseWord 1 72
theorem init1_72 : initialOK (boxAt 1 72) (cachedGrid 1 72) base1_72 = true ∧
    basicTree 1 72 base1_72 = true := by
  have h : (initialOK (boxAt 1 72) (cachedGrid 1 72) base1_72 &&
      basicTree 1 72 base1_72) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_72 : Prepared 1 72 := Or.inr ⟨base1_72,init1_72⟩
def base1_73 : Nat := baseWord 1 73
theorem init1_73 : initialOK (boxAt 1 73) (cachedGrid 1 73) base1_73 = true ∧
    basicTree 1 73 base1_73 = true := by
  have h : (initialOK (boxAt 1 73) (cachedGrid 1 73) base1_73 &&
      basicTree 1 73 base1_73) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_73 : Prepared 1 73 := Or.inr ⟨base1_73,init1_73⟩
def base1_74 : Nat := baseWord 1 74
theorem init1_74 : initialOK (boxAt 1 74) (cachedGrid 1 74) base1_74 = true ∧
    basicTree 1 74 base1_74 = true := by
  have h : (initialOK (boxAt 1 74) (cachedGrid 1 74) base1_74 &&
      basicTree 1 74 base1_74) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_74 : Prepared 1 74 := Or.inr ⟨base1_74,init1_74⟩
def base1_75 : Nat := baseWord 1 75
theorem init1_75 : initialOK (boxAt 1 75) (cachedGrid 1 75) base1_75 = true ∧
    basicTree 1 75 base1_75 = true := by
  have h : (initialOK (boxAt 1 75) (cachedGrid 1 75) base1_75 &&
      basicTree 1 75 base1_75) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_75 : Prepared 1 75 := Or.inr ⟨base1_75,init1_75⟩
def base1_76 : Nat := baseWord 1 76
theorem init1_76 : initialOK (boxAt 1 76) (cachedGrid 1 76) base1_76 = true ∧
    basicTree 1 76 base1_76 = true := by
  have h : (initialOK (boxAt 1 76) (cachedGrid 1 76) base1_76 &&
      basicTree 1 76 base1_76) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_76 : Prepared 1 76 := Or.inr ⟨base1_76,init1_76⟩
def base1_77 : Nat := baseWord 1 77
theorem init1_77 : initialOK (boxAt 1 77) (cachedGrid 1 77) base1_77 = true ∧
    basicTree 1 77 base1_77 = true := by
  have h : (initialOK (boxAt 1 77) (cachedGrid 1 77) base1_77 &&
      basicTree 1 77 base1_77) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_77 : Prepared 1 77 := Or.inr ⟨base1_77,init1_77⟩
def base1_78 : Nat := baseWord 1 78
theorem init1_78 : initialOK (boxAt 1 78) (cachedGrid 1 78) base1_78 = true ∧
    basicTree 1 78 base1_78 = true := by
  have h : (initialOK (boxAt 1 78) (cachedGrid 1 78) base1_78 &&
      basicTree 1 78 base1_78) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_78 : Prepared 1 78 := Or.inr ⟨base1_78,init1_78⟩
def base1_79 : Nat := baseWord 1 79
theorem init1_79 : initialOK (boxAt 1 79) (cachedGrid 1 79) base1_79 = true ∧
    basicTree 1 79 base1_79 = true := by
  have h : (initialOK (boxAt 1 79) (cachedGrid 1 79) base1_79 &&
      basicTree 1 79 base1_79) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_79 : Prepared 1 79 := Or.inr ⟨base1_79,init1_79⟩

end Stage8Universal.D512
