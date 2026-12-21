import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base46_64 : Nat := baseWord 46 64
theorem init46_64 : initialOK (boxAt 46 64) (cachedGrid 46 64) base46_64 = true ∧
    basicTree 46 64 base46_64 = true := by
  have h : (initialOK (boxAt 46 64) (cachedGrid 46 64) base46_64 &&
      basicTree 46 64 base46_64) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_64 : Prepared 46 64 := Or.inr ⟨base46_64,init46_64⟩
def base46_65 : Nat := baseWord 46 65
theorem init46_65 : initialOK (boxAt 46 65) (cachedGrid 46 65) base46_65 = true ∧
    basicTree 46 65 base46_65 = true := by
  have h : (initialOK (boxAt 46 65) (cachedGrid 46 65) base46_65 &&
      basicTree 46 65 base46_65) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_65 : Prepared 46 65 := Or.inr ⟨base46_65,init46_65⟩
def base46_66 : Nat := baseWord 46 66
theorem init46_66 : initialOK (boxAt 46 66) (cachedGrid 46 66) base46_66 = true ∧
    basicTree 46 66 base46_66 = true := by
  have h : (initialOK (boxAt 46 66) (cachedGrid 46 66) base46_66 &&
      basicTree 46 66 base46_66) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_66 : Prepared 46 66 := Or.inr ⟨base46_66,init46_66⟩
def base46_67 : Nat := baseWord 46 67
theorem init46_67 : initialOK (boxAt 46 67) (cachedGrid 46 67) base46_67 = true ∧
    basicTree 46 67 base46_67 = true := by
  have h : (initialOK (boxAt 46 67) (cachedGrid 46 67) base46_67 &&
      basicTree 46 67 base46_67) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_67 : Prepared 46 67 := Or.inr ⟨base46_67,init46_67⟩
def base46_68 : Nat := baseWord 46 68
theorem init46_68 : initialOK (boxAt 46 68) (cachedGrid 46 68) base46_68 = true ∧
    basicTree 46 68 base46_68 = true := by
  have h : (initialOK (boxAt 46 68) (cachedGrid 46 68) base46_68 &&
      basicTree 46 68 base46_68) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_68 : Prepared 46 68 := Or.inr ⟨base46_68,init46_68⟩
def base46_69 : Nat := baseWord 46 69
theorem init46_69 : initialOK (boxAt 46 69) (cachedGrid 46 69) base46_69 = true ∧
    basicTree 46 69 base46_69 = true := by
  have h : (initialOK (boxAt 46 69) (cachedGrid 46 69) base46_69 &&
      basicTree 46 69 base46_69) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_69 : Prepared 46 69 := Or.inr ⟨base46_69,init46_69⟩
def base46_70 : Nat := baseWord 46 70
theorem init46_70 : initialOK (boxAt 46 70) (cachedGrid 46 70) base46_70 = true ∧
    basicTree 46 70 base46_70 = true := by
  have h : (initialOK (boxAt 46 70) (cachedGrid 46 70) base46_70 &&
      basicTree 46 70 base46_70) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_70 : Prepared 46 70 := Or.inr ⟨base46_70,init46_70⟩
def base46_71 : Nat := baseWord 46 71
theorem init46_71 : initialOK (boxAt 46 71) (cachedGrid 46 71) base46_71 = true ∧
    basicTree 46 71 base46_71 = true := by
  have h : (initialOK (boxAt 46 71) (cachedGrid 46 71) base46_71 &&
      basicTree 46 71 base46_71) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_71 : Prepared 46 71 := Or.inr ⟨base46_71,init46_71⟩
def base46_72 : Nat := baseWord 46 72
theorem init46_72 : initialOK (boxAt 46 72) (cachedGrid 46 72) base46_72 = true ∧
    basicTree 46 72 base46_72 = true := by
  have h : (initialOK (boxAt 46 72) (cachedGrid 46 72) base46_72 &&
      basicTree 46 72 base46_72) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_72 : Prepared 46 72 := Or.inr ⟨base46_72,init46_72⟩
def base46_73 : Nat := baseWord 46 73
theorem init46_73 : initialOK (boxAt 46 73) (cachedGrid 46 73) base46_73 = true ∧
    basicTree 46 73 base46_73 = true := by
  have h : (initialOK (boxAt 46 73) (cachedGrid 46 73) base46_73 &&
      basicTree 46 73 base46_73) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_73 : Prepared 46 73 := Or.inr ⟨base46_73,init46_73⟩
def base46_74 : Nat := baseWord 46 74
theorem init46_74 : initialOK (boxAt 46 74) (cachedGrid 46 74) base46_74 = true ∧
    basicTree 46 74 base46_74 = true := by
  have h : (initialOK (boxAt 46 74) (cachedGrid 46 74) base46_74 &&
      basicTree 46 74 base46_74) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_74 : Prepared 46 74 := Or.inr ⟨base46_74,init46_74⟩
def base46_75 : Nat := baseWord 46 75
theorem init46_75 : initialOK (boxAt 46 75) (cachedGrid 46 75) base46_75 = true ∧
    basicTree 46 75 base46_75 = true := by
  have h : (initialOK (boxAt 46 75) (cachedGrid 46 75) base46_75 &&
      basicTree 46 75 base46_75) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_75 : Prepared 46 75 := Or.inr ⟨base46_75,init46_75⟩
def base46_76 : Nat := baseWord 46 76
theorem init46_76 : initialOK (boxAt 46 76) (cachedGrid 46 76) base46_76 = true ∧
    basicTree 46 76 base46_76 = true := by
  have h : (initialOK (boxAt 46 76) (cachedGrid 46 76) base46_76 &&
      basicTree 46 76 base46_76) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_76 : Prepared 46 76 := Or.inr ⟨base46_76,init46_76⟩
def base46_77 : Nat := baseWord 46 77
theorem init46_77 : initialOK (boxAt 46 77) (cachedGrid 46 77) base46_77 = true ∧
    basicTree 46 77 base46_77 = true := by
  have h : (initialOK (boxAt 46 77) (cachedGrid 46 77) base46_77 &&
      basicTree 46 77 base46_77) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_77 : Prepared 46 77 := Or.inr ⟨base46_77,init46_77⟩
def base46_78 : Nat := baseWord 46 78
theorem init46_78 : initialOK (boxAt 46 78) (cachedGrid 46 78) base46_78 = true ∧
    basicTree 46 78 base46_78 = true := by
  have h : (initialOK (boxAt 46 78) (cachedGrid 46 78) base46_78 &&
      basicTree 46 78 base46_78) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_78 : Prepared 46 78 := Or.inr ⟨base46_78,init46_78⟩
def base46_79 : Nat := baseWord 46 79
theorem init46_79 : initialOK (boxAt 46 79) (cachedGrid 46 79) base46_79 = true ∧
    basicTree 46 79 base46_79 = true := by
  have h : (initialOK (boxAt 46 79) (cachedGrid 46 79) base46_79 &&
      basicTree 46 79 base46_79) = true := by
    rw [basicTree, treeAt_row 46 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep46_79 : Prepared 46 79 := Or.inr ⟨base46_79,init46_79⟩

end Stage8Universal.D512
