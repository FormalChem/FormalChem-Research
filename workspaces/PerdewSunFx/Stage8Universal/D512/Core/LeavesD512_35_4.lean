import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base35_64 : Nat := baseWord 35 64
theorem init35_64 : initialOK (boxAt 35 64) (cachedGrid 35 64) base35_64 = true ∧
    basicTree 35 64 base35_64 = true := by
  have h : (initialOK (boxAt 35 64) (cachedGrid 35 64) base35_64 &&
      basicTree 35 64 base35_64) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_64 : Prepared 35 64 := Or.inr ⟨base35_64,init35_64⟩
def base35_65 : Nat := baseWord 35 65
theorem init35_65 : initialOK (boxAt 35 65) (cachedGrid 35 65) base35_65 = true ∧
    basicTree 35 65 base35_65 = true := by
  have h : (initialOK (boxAt 35 65) (cachedGrid 35 65) base35_65 &&
      basicTree 35 65 base35_65) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_65 : Prepared 35 65 := Or.inr ⟨base35_65,init35_65⟩
def base35_66 : Nat := baseWord 35 66
theorem init35_66 : initialOK (boxAt 35 66) (cachedGrid 35 66) base35_66 = true ∧
    basicTree 35 66 base35_66 = true := by
  have h : (initialOK (boxAt 35 66) (cachedGrid 35 66) base35_66 &&
      basicTree 35 66 base35_66) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_66 : Prepared 35 66 := Or.inr ⟨base35_66,init35_66⟩
def base35_67 : Nat := baseWord 35 67
theorem init35_67 : initialOK (boxAt 35 67) (cachedGrid 35 67) base35_67 = true ∧
    basicTree 35 67 base35_67 = true := by
  have h : (initialOK (boxAt 35 67) (cachedGrid 35 67) base35_67 &&
      basicTree 35 67 base35_67) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_67 : Prepared 35 67 := Or.inr ⟨base35_67,init35_67⟩
def base35_68 : Nat := baseWord 35 68
theorem init35_68 : initialOK (boxAt 35 68) (cachedGrid 35 68) base35_68 = true ∧
    basicTree 35 68 base35_68 = true := by
  have h : (initialOK (boxAt 35 68) (cachedGrid 35 68) base35_68 &&
      basicTree 35 68 base35_68) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_68 : Prepared 35 68 := Or.inr ⟨base35_68,init35_68⟩
def base35_69 : Nat := baseWord 35 69
theorem init35_69 : initialOK (boxAt 35 69) (cachedGrid 35 69) base35_69 = true ∧
    basicTree 35 69 base35_69 = true := by
  have h : (initialOK (boxAt 35 69) (cachedGrid 35 69) base35_69 &&
      basicTree 35 69 base35_69) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_69 : Prepared 35 69 := Or.inr ⟨base35_69,init35_69⟩
def base35_70 : Nat := baseWord 35 70
theorem init35_70 : initialOK (boxAt 35 70) (cachedGrid 35 70) base35_70 = true ∧
    basicTree 35 70 base35_70 = true := by
  have h : (initialOK (boxAt 35 70) (cachedGrid 35 70) base35_70 &&
      basicTree 35 70 base35_70) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_70 : Prepared 35 70 := Or.inr ⟨base35_70,init35_70⟩
def base35_71 : Nat := baseWord 35 71
theorem init35_71 : initialOK (boxAt 35 71) (cachedGrid 35 71) base35_71 = true ∧
    basicTree 35 71 base35_71 = true := by
  have h : (initialOK (boxAt 35 71) (cachedGrid 35 71) base35_71 &&
      basicTree 35 71 base35_71) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_71 : Prepared 35 71 := Or.inr ⟨base35_71,init35_71⟩
def base35_72 : Nat := baseWord 35 72
theorem init35_72 : initialOK (boxAt 35 72) (cachedGrid 35 72) base35_72 = true ∧
    basicTree 35 72 base35_72 = true := by
  have h : (initialOK (boxAt 35 72) (cachedGrid 35 72) base35_72 &&
      basicTree 35 72 base35_72) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_72 : Prepared 35 72 := Or.inr ⟨base35_72,init35_72⟩
def base35_73 : Nat := baseWord 35 73
theorem init35_73 : initialOK (boxAt 35 73) (cachedGrid 35 73) base35_73 = true ∧
    basicTree 35 73 base35_73 = true := by
  have h : (initialOK (boxAt 35 73) (cachedGrid 35 73) base35_73 &&
      basicTree 35 73 base35_73) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_73 : Prepared 35 73 := Or.inr ⟨base35_73,init35_73⟩
def base35_74 : Nat := baseWord 35 74
theorem init35_74 : initialOK (boxAt 35 74) (cachedGrid 35 74) base35_74 = true ∧
    basicTree 35 74 base35_74 = true := by
  have h : (initialOK (boxAt 35 74) (cachedGrid 35 74) base35_74 &&
      basicTree 35 74 base35_74) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_74 : Prepared 35 74 := Or.inr ⟨base35_74,init35_74⟩
def base35_75 : Nat := baseWord 35 75
theorem init35_75 : initialOK (boxAt 35 75) (cachedGrid 35 75) base35_75 = true ∧
    basicTree 35 75 base35_75 = true := by
  have h : (initialOK (boxAt 35 75) (cachedGrid 35 75) base35_75 &&
      basicTree 35 75 base35_75) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_75 : Prepared 35 75 := Or.inr ⟨base35_75,init35_75⟩
def base35_76 : Nat := baseWord 35 76
theorem init35_76 : initialOK (boxAt 35 76) (cachedGrid 35 76) base35_76 = true ∧
    basicTree 35 76 base35_76 = true := by
  have h : (initialOK (boxAt 35 76) (cachedGrid 35 76) base35_76 &&
      basicTree 35 76 base35_76) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_76 : Prepared 35 76 := Or.inr ⟨base35_76,init35_76⟩
def base35_77 : Nat := baseWord 35 77
theorem init35_77 : initialOK (boxAt 35 77) (cachedGrid 35 77) base35_77 = true ∧
    basicTree 35 77 base35_77 = true := by
  have h : (initialOK (boxAt 35 77) (cachedGrid 35 77) base35_77 &&
      basicTree 35 77 base35_77) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_77 : Prepared 35 77 := Or.inr ⟨base35_77,init35_77⟩
def base35_78 : Nat := baseWord 35 78
theorem init35_78 : initialOK (boxAt 35 78) (cachedGrid 35 78) base35_78 = true ∧
    basicTree 35 78 base35_78 = true := by
  have h : (initialOK (boxAt 35 78) (cachedGrid 35 78) base35_78 &&
      basicTree 35 78 base35_78) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_78 : Prepared 35 78 := Or.inr ⟨base35_78,init35_78⟩
def base35_79 : Nat := baseWord 35 79
theorem init35_79 : initialOK (boxAt 35 79) (cachedGrid 35 79) base35_79 = true ∧
    basicTree 35 79 base35_79 = true := by
  have h : (initialOK (boxAt 35 79) (cachedGrid 35 79) base35_79 &&
      basicTree 35 79 base35_79) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_79 : Prepared 35 79 := Or.inr ⟨base35_79,init35_79⟩

end Stage8Universal.D512
