import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base55_64 : Nat := baseWord 55 64
theorem init55_64 : initialOK (boxAt 55 64) (cachedGrid 55 64) base55_64 = true ∧
    basicTree 55 64 base55_64 = true := by
  have h : (initialOK (boxAt 55 64) (cachedGrid 55 64) base55_64 &&
      basicTree 55 64 base55_64) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_64 : Prepared 55 64 := Or.inr ⟨base55_64,init55_64⟩
def base55_65 : Nat := baseWord 55 65
theorem init55_65 : initialOK (boxAt 55 65) (cachedGrid 55 65) base55_65 = true ∧
    basicTree 55 65 base55_65 = true := by
  have h : (initialOK (boxAt 55 65) (cachedGrid 55 65) base55_65 &&
      basicTree 55 65 base55_65) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_65 : Prepared 55 65 := Or.inr ⟨base55_65,init55_65⟩
def base55_66 : Nat := baseWord 55 66
theorem init55_66 : initialOK (boxAt 55 66) (cachedGrid 55 66) base55_66 = true ∧
    basicTree 55 66 base55_66 = true := by
  have h : (initialOK (boxAt 55 66) (cachedGrid 55 66) base55_66 &&
      basicTree 55 66 base55_66) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_66 : Prepared 55 66 := Or.inr ⟨base55_66,init55_66⟩
def base55_67 : Nat := baseWord 55 67
theorem init55_67 : initialOK (boxAt 55 67) (cachedGrid 55 67) base55_67 = true ∧
    basicTree 55 67 base55_67 = true := by
  have h : (initialOK (boxAt 55 67) (cachedGrid 55 67) base55_67 &&
      basicTree 55 67 base55_67) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_67 : Prepared 55 67 := Or.inr ⟨base55_67,init55_67⟩
def base55_68 : Nat := baseWord 55 68
theorem init55_68 : initialOK (boxAt 55 68) (cachedGrid 55 68) base55_68 = true ∧
    basicTree 55 68 base55_68 = true := by
  have h : (initialOK (boxAt 55 68) (cachedGrid 55 68) base55_68 &&
      basicTree 55 68 base55_68) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_68 : Prepared 55 68 := Or.inr ⟨base55_68,init55_68⟩
def base55_69 : Nat := baseWord 55 69
theorem init55_69 : initialOK (boxAt 55 69) (cachedGrid 55 69) base55_69 = true ∧
    basicTree 55 69 base55_69 = true := by
  have h : (initialOK (boxAt 55 69) (cachedGrid 55 69) base55_69 &&
      basicTree 55 69 base55_69) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_69 : Prepared 55 69 := Or.inr ⟨base55_69,init55_69⟩
def base55_70 : Nat := baseWord 55 70
theorem init55_70 : initialOK (boxAt 55 70) (cachedGrid 55 70) base55_70 = true ∧
    basicTree 55 70 base55_70 = true := by
  have h : (initialOK (boxAt 55 70) (cachedGrid 55 70) base55_70 &&
      basicTree 55 70 base55_70) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_70 : Prepared 55 70 := Or.inr ⟨base55_70,init55_70⟩
def base55_71 : Nat := baseWord 55 71
theorem init55_71 : initialOK (boxAt 55 71) (cachedGrid 55 71) base55_71 = true ∧
    basicTree 55 71 base55_71 = true := by
  have h : (initialOK (boxAt 55 71) (cachedGrid 55 71) base55_71 &&
      basicTree 55 71 base55_71) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_71 : Prepared 55 71 := Or.inr ⟨base55_71,init55_71⟩
def base55_72 : Nat := baseWord 55 72
theorem init55_72 : initialOK (boxAt 55 72) (cachedGrid 55 72) base55_72 = true ∧
    basicTree 55 72 base55_72 = true := by
  have h : (initialOK (boxAt 55 72) (cachedGrid 55 72) base55_72 &&
      basicTree 55 72 base55_72) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_72 : Prepared 55 72 := Or.inr ⟨base55_72,init55_72⟩
def base55_73 : Nat := baseWord 55 73
theorem init55_73 : initialOK (boxAt 55 73) (cachedGrid 55 73) base55_73 = true ∧
    basicTree 55 73 base55_73 = true := by
  have h : (initialOK (boxAt 55 73) (cachedGrid 55 73) base55_73 &&
      basicTree 55 73 base55_73) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_73 : Prepared 55 73 := Or.inr ⟨base55_73,init55_73⟩
def base55_74 : Nat := baseWord 55 74
theorem init55_74 : initialOK (boxAt 55 74) (cachedGrid 55 74) base55_74 = true ∧
    basicTree 55 74 base55_74 = true := by
  have h : (initialOK (boxAt 55 74) (cachedGrid 55 74) base55_74 &&
      basicTree 55 74 base55_74) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_74 : Prepared 55 74 := Or.inr ⟨base55_74,init55_74⟩
def base55_75 : Nat := baseWord 55 75
theorem init55_75 : initialOK (boxAt 55 75) (cachedGrid 55 75) base55_75 = true ∧
    basicTree 55 75 base55_75 = true := by
  have h : (initialOK (boxAt 55 75) (cachedGrid 55 75) base55_75 &&
      basicTree 55 75 base55_75) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_75 : Prepared 55 75 := Or.inr ⟨base55_75,init55_75⟩
def base55_76 : Nat := baseWord 55 76
theorem init55_76 : initialOK (boxAt 55 76) (cachedGrid 55 76) base55_76 = true ∧
    basicTree 55 76 base55_76 = true := by
  have h : (initialOK (boxAt 55 76) (cachedGrid 55 76) base55_76 &&
      basicTree 55 76 base55_76) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_76 : Prepared 55 76 := Or.inr ⟨base55_76,init55_76⟩
def base55_77 : Nat := baseWord 55 77
theorem init55_77 : initialOK (boxAt 55 77) (cachedGrid 55 77) base55_77 = true ∧
    basicTree 55 77 base55_77 = true := by
  have h : (initialOK (boxAt 55 77) (cachedGrid 55 77) base55_77 &&
      basicTree 55 77 base55_77) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_77 : Prepared 55 77 := Or.inr ⟨base55_77,init55_77⟩
def base55_78 : Nat := baseWord 55 78
theorem init55_78 : initialOK (boxAt 55 78) (cachedGrid 55 78) base55_78 = true ∧
    basicTree 55 78 base55_78 = true := by
  have h : (initialOK (boxAt 55 78) (cachedGrid 55 78) base55_78 &&
      basicTree 55 78 base55_78) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_78 : Prepared 55 78 := Or.inr ⟨base55_78,init55_78⟩
def base55_79 : Nat := baseWord 55 79
theorem init55_79 : initialOK (boxAt 55 79) (cachedGrid 55 79) base55_79 = true ∧
    basicTree 55 79 base55_79 = true := by
  have h : (initialOK (boxAt 55 79) (cachedGrid 55 79) base55_79 &&
      basicTree 55 79 base55_79) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_79 : Prepared 55 79 := Or.inr ⟨base55_79,init55_79⟩

end Stage8Universal.D512
