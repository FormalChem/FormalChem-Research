import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_64 : Nat := baseWord 6 64
theorem init6_64 : initialOK (boxAt 6 64) (cachedGrid 6 64) base6_64 = true ∧
    basicTree 6 64 base6_64 = true := by
  have h : (initialOK (boxAt 6 64) (cachedGrid 6 64) base6_64 &&
      basicTree 6 64 base6_64) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_64 : Prepared 6 64 := Or.inr ⟨base6_64,init6_64⟩
def base6_65 : Nat := baseWord 6 65
theorem init6_65 : initialOK (boxAt 6 65) (cachedGrid 6 65) base6_65 = true ∧
    basicTree 6 65 base6_65 = true := by
  have h : (initialOK (boxAt 6 65) (cachedGrid 6 65) base6_65 &&
      basicTree 6 65 base6_65) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_65 : Prepared 6 65 := Or.inr ⟨base6_65,init6_65⟩
def base6_66 : Nat := baseWord 6 66
theorem init6_66 : initialOK (boxAt 6 66) (cachedGrid 6 66) base6_66 = true ∧
    basicTree 6 66 base6_66 = true := by
  have h : (initialOK (boxAt 6 66) (cachedGrid 6 66) base6_66 &&
      basicTree 6 66 base6_66) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_66 : Prepared 6 66 := Or.inr ⟨base6_66,init6_66⟩
def base6_67 : Nat := baseWord 6 67
theorem init6_67 : initialOK (boxAt 6 67) (cachedGrid 6 67) base6_67 = true ∧
    basicTree 6 67 base6_67 = true := by
  have h : (initialOK (boxAt 6 67) (cachedGrid 6 67) base6_67 &&
      basicTree 6 67 base6_67) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_67 : Prepared 6 67 := Or.inr ⟨base6_67,init6_67⟩
def base6_68 : Nat := baseWord 6 68
theorem init6_68 : initialOK (boxAt 6 68) (cachedGrid 6 68) base6_68 = true ∧
    basicTree 6 68 base6_68 = true := by
  have h : (initialOK (boxAt 6 68) (cachedGrid 6 68) base6_68 &&
      basicTree 6 68 base6_68) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_68 : Prepared 6 68 := Or.inr ⟨base6_68,init6_68⟩
def base6_69 : Nat := baseWord 6 69
theorem init6_69 : initialOK (boxAt 6 69) (cachedGrid 6 69) base6_69 = true ∧
    basicTree 6 69 base6_69 = true := by
  have h : (initialOK (boxAt 6 69) (cachedGrid 6 69) base6_69 &&
      basicTree 6 69 base6_69) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_69 : Prepared 6 69 := Or.inr ⟨base6_69,init6_69⟩
def base6_70 : Nat := baseWord 6 70
theorem init6_70 : initialOK (boxAt 6 70) (cachedGrid 6 70) base6_70 = true ∧
    basicTree 6 70 base6_70 = true := by
  have h : (initialOK (boxAt 6 70) (cachedGrid 6 70) base6_70 &&
      basicTree 6 70 base6_70) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_70 : Prepared 6 70 := Or.inr ⟨base6_70,init6_70⟩
def base6_71 : Nat := baseWord 6 71
theorem init6_71 : initialOK (boxAt 6 71) (cachedGrid 6 71) base6_71 = true ∧
    basicTree 6 71 base6_71 = true := by
  have h : (initialOK (boxAt 6 71) (cachedGrid 6 71) base6_71 &&
      basicTree 6 71 base6_71) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_71 : Prepared 6 71 := Or.inr ⟨base6_71,init6_71⟩
def base6_72 : Nat := baseWord 6 72
theorem init6_72 : initialOK (boxAt 6 72) (cachedGrid 6 72) base6_72 = true ∧
    basicTree 6 72 base6_72 = true := by
  have h : (initialOK (boxAt 6 72) (cachedGrid 6 72) base6_72 &&
      basicTree 6 72 base6_72) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_72 : Prepared 6 72 := Or.inr ⟨base6_72,init6_72⟩
def base6_73 : Nat := baseWord 6 73
theorem init6_73 : initialOK (boxAt 6 73) (cachedGrid 6 73) base6_73 = true ∧
    basicTree 6 73 base6_73 = true := by
  have h : (initialOK (boxAt 6 73) (cachedGrid 6 73) base6_73 &&
      basicTree 6 73 base6_73) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_73 : Prepared 6 73 := Or.inr ⟨base6_73,init6_73⟩
def base6_74 : Nat := baseWord 6 74
theorem init6_74 : initialOK (boxAt 6 74) (cachedGrid 6 74) base6_74 = true ∧
    basicTree 6 74 base6_74 = true := by
  have h : (initialOK (boxAt 6 74) (cachedGrid 6 74) base6_74 &&
      basicTree 6 74 base6_74) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_74 : Prepared 6 74 := Or.inr ⟨base6_74,init6_74⟩
def base6_75 : Nat := baseWord 6 75
theorem init6_75 : initialOK (boxAt 6 75) (cachedGrid 6 75) base6_75 = true ∧
    basicTree 6 75 base6_75 = true := by
  have h : (initialOK (boxAt 6 75) (cachedGrid 6 75) base6_75 &&
      basicTree 6 75 base6_75) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_75 : Prepared 6 75 := Or.inr ⟨base6_75,init6_75⟩
def base6_76 : Nat := baseWord 6 76
theorem init6_76 : initialOK (boxAt 6 76) (cachedGrid 6 76) base6_76 = true ∧
    basicTree 6 76 base6_76 = true := by
  have h : (initialOK (boxAt 6 76) (cachedGrid 6 76) base6_76 &&
      basicTree 6 76 base6_76) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_76 : Prepared 6 76 := Or.inr ⟨base6_76,init6_76⟩
def base6_77 : Nat := baseWord 6 77
theorem init6_77 : initialOK (boxAt 6 77) (cachedGrid 6 77) base6_77 = true ∧
    basicTree 6 77 base6_77 = true := by
  have h : (initialOK (boxAt 6 77) (cachedGrid 6 77) base6_77 &&
      basicTree 6 77 base6_77) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_77 : Prepared 6 77 := Or.inr ⟨base6_77,init6_77⟩
def base6_78 : Nat := baseWord 6 78
theorem init6_78 : initialOK (boxAt 6 78) (cachedGrid 6 78) base6_78 = true ∧
    basicTree 6 78 base6_78 = true := by
  have h : (initialOK (boxAt 6 78) (cachedGrid 6 78) base6_78 &&
      basicTree 6 78 base6_78) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_78 : Prepared 6 78 := Or.inr ⟨base6_78,init6_78⟩
def base6_79 : Nat := baseWord 6 79
theorem init6_79 : initialOK (boxAt 6 79) (cachedGrid 6 79) base6_79 = true ∧
    basicTree 6 79 base6_79 = true := by
  have h : (initialOK (boxAt 6 79) (cachedGrid 6 79) base6_79 &&
      basicTree 6 79 base6_79) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_79 : Prepared 6 79 := Or.inr ⟨base6_79,init6_79⟩

end Stage8Universal.D512
