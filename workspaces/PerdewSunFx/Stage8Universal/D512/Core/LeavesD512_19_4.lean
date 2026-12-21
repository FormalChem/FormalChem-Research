import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base19_64 : Nat := baseWord 19 64
theorem init19_64 : initialOK (boxAt 19 64) (cachedGrid 19 64) base19_64 = true ∧
    basicTree 19 64 base19_64 = true := by
  have h : (initialOK (boxAt 19 64) (cachedGrid 19 64) base19_64 &&
      basicTree 19 64 base19_64) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_64 : Prepared 19 64 := Or.inr ⟨base19_64,init19_64⟩
def base19_65 : Nat := baseWord 19 65
theorem init19_65 : initialOK (boxAt 19 65) (cachedGrid 19 65) base19_65 = true ∧
    basicTree 19 65 base19_65 = true := by
  have h : (initialOK (boxAt 19 65) (cachedGrid 19 65) base19_65 &&
      basicTree 19 65 base19_65) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_65 : Prepared 19 65 := Or.inr ⟨base19_65,init19_65⟩
def base19_66 : Nat := baseWord 19 66
theorem init19_66 : initialOK (boxAt 19 66) (cachedGrid 19 66) base19_66 = true ∧
    basicTree 19 66 base19_66 = true := by
  have h : (initialOK (boxAt 19 66) (cachedGrid 19 66) base19_66 &&
      basicTree 19 66 base19_66) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_66 : Prepared 19 66 := Or.inr ⟨base19_66,init19_66⟩
def base19_67 : Nat := baseWord 19 67
theorem init19_67 : initialOK (boxAt 19 67) (cachedGrid 19 67) base19_67 = true ∧
    basicTree 19 67 base19_67 = true := by
  have h : (initialOK (boxAt 19 67) (cachedGrid 19 67) base19_67 &&
      basicTree 19 67 base19_67) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_67 : Prepared 19 67 := Or.inr ⟨base19_67,init19_67⟩
def base19_68 : Nat := baseWord 19 68
theorem init19_68 : initialOK (boxAt 19 68) (cachedGrid 19 68) base19_68 = true ∧
    basicTree 19 68 base19_68 = true := by
  have h : (initialOK (boxAt 19 68) (cachedGrid 19 68) base19_68 &&
      basicTree 19 68 base19_68) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_68 : Prepared 19 68 := Or.inr ⟨base19_68,init19_68⟩
def base19_69 : Nat := baseWord 19 69
theorem init19_69 : initialOK (boxAt 19 69) (cachedGrid 19 69) base19_69 = true ∧
    basicTree 19 69 base19_69 = true := by
  have h : (initialOK (boxAt 19 69) (cachedGrid 19 69) base19_69 &&
      basicTree 19 69 base19_69) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_69 : Prepared 19 69 := Or.inr ⟨base19_69,init19_69⟩
def base19_70 : Nat := baseWord 19 70
theorem init19_70 : initialOK (boxAt 19 70) (cachedGrid 19 70) base19_70 = true ∧
    basicTree 19 70 base19_70 = true := by
  have h : (initialOK (boxAt 19 70) (cachedGrid 19 70) base19_70 &&
      basicTree 19 70 base19_70) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_70 : Prepared 19 70 := Or.inr ⟨base19_70,init19_70⟩
def base19_71 : Nat := baseWord 19 71
theorem init19_71 : initialOK (boxAt 19 71) (cachedGrid 19 71) base19_71 = true ∧
    basicTree 19 71 base19_71 = true := by
  have h : (initialOK (boxAt 19 71) (cachedGrid 19 71) base19_71 &&
      basicTree 19 71 base19_71) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_71 : Prepared 19 71 := Or.inr ⟨base19_71,init19_71⟩
def base19_72 : Nat := baseWord 19 72
theorem init19_72 : initialOK (boxAt 19 72) (cachedGrid 19 72) base19_72 = true ∧
    basicTree 19 72 base19_72 = true := by
  have h : (initialOK (boxAt 19 72) (cachedGrid 19 72) base19_72 &&
      basicTree 19 72 base19_72) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_72 : Prepared 19 72 := Or.inr ⟨base19_72,init19_72⟩
def base19_73 : Nat := baseWord 19 73
theorem init19_73 : initialOK (boxAt 19 73) (cachedGrid 19 73) base19_73 = true ∧
    basicTree 19 73 base19_73 = true := by
  have h : (initialOK (boxAt 19 73) (cachedGrid 19 73) base19_73 &&
      basicTree 19 73 base19_73) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_73 : Prepared 19 73 := Or.inr ⟨base19_73,init19_73⟩
def base19_74 : Nat := baseWord 19 74
theorem init19_74 : initialOK (boxAt 19 74) (cachedGrid 19 74) base19_74 = true ∧
    basicTree 19 74 base19_74 = true := by
  have h : (initialOK (boxAt 19 74) (cachedGrid 19 74) base19_74 &&
      basicTree 19 74 base19_74) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_74 : Prepared 19 74 := Or.inr ⟨base19_74,init19_74⟩
def base19_75 : Nat := baseWord 19 75
theorem init19_75 : initialOK (boxAt 19 75) (cachedGrid 19 75) base19_75 = true ∧
    basicTree 19 75 base19_75 = true := by
  have h : (initialOK (boxAt 19 75) (cachedGrid 19 75) base19_75 &&
      basicTree 19 75 base19_75) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_75 : Prepared 19 75 := Or.inr ⟨base19_75,init19_75⟩
def base19_76 : Nat := baseWord 19 76
theorem init19_76 : initialOK (boxAt 19 76) (cachedGrid 19 76) base19_76 = true ∧
    basicTree 19 76 base19_76 = true := by
  have h : (initialOK (boxAt 19 76) (cachedGrid 19 76) base19_76 &&
      basicTree 19 76 base19_76) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_76 : Prepared 19 76 := Or.inr ⟨base19_76,init19_76⟩
def base19_77 : Nat := baseWord 19 77
theorem init19_77 : initialOK (boxAt 19 77) (cachedGrid 19 77) base19_77 = true ∧
    basicTree 19 77 base19_77 = true := by
  have h : (initialOK (boxAt 19 77) (cachedGrid 19 77) base19_77 &&
      basicTree 19 77 base19_77) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_77 : Prepared 19 77 := Or.inr ⟨base19_77,init19_77⟩
def base19_78 : Nat := baseWord 19 78
theorem init19_78 : initialOK (boxAt 19 78) (cachedGrid 19 78) base19_78 = true ∧
    basicTree 19 78 base19_78 = true := by
  have h : (initialOK (boxAt 19 78) (cachedGrid 19 78) base19_78 &&
      basicTree 19 78 base19_78) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_78 : Prepared 19 78 := Or.inr ⟨base19_78,init19_78⟩
def base19_79 : Nat := baseWord 19 79
theorem init19_79 : initialOK (boxAt 19 79) (cachedGrid 19 79) base19_79 = true ∧
    basicTree 19 79 base19_79 = true := by
  have h : (initialOK (boxAt 19 79) (cachedGrid 19 79) base19_79 &&
      basicTree 19 79 base19_79) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_79 : Prepared 19 79 := Or.inr ⟨base19_79,init19_79⟩

end Stage8Universal.D512
