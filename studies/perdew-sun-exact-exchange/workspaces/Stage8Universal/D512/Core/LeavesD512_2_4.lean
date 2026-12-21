import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base2_64 : Nat := baseWord 2 64
theorem init2_64 : initialOK (boxAt 2 64) (cachedGrid 2 64) base2_64 = true ∧
    basicTree 2 64 base2_64 = true := by
  have h : (initialOK (boxAt 2 64) (cachedGrid 2 64) base2_64 &&
      basicTree 2 64 base2_64) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_64 : Prepared 2 64 := Or.inr ⟨base2_64,init2_64⟩
def base2_65 : Nat := baseWord 2 65
theorem init2_65 : initialOK (boxAt 2 65) (cachedGrid 2 65) base2_65 = true ∧
    basicTree 2 65 base2_65 = true := by
  have h : (initialOK (boxAt 2 65) (cachedGrid 2 65) base2_65 &&
      basicTree 2 65 base2_65) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_65 : Prepared 2 65 := Or.inr ⟨base2_65,init2_65⟩
def base2_66 : Nat := baseWord 2 66
theorem init2_66 : initialOK (boxAt 2 66) (cachedGrid 2 66) base2_66 = true ∧
    basicTree 2 66 base2_66 = true := by
  have h : (initialOK (boxAt 2 66) (cachedGrid 2 66) base2_66 &&
      basicTree 2 66 base2_66) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_66 : Prepared 2 66 := Or.inr ⟨base2_66,init2_66⟩
def base2_67 : Nat := baseWord 2 67
theorem init2_67 : initialOK (boxAt 2 67) (cachedGrid 2 67) base2_67 = true ∧
    basicTree 2 67 base2_67 = true := by
  have h : (initialOK (boxAt 2 67) (cachedGrid 2 67) base2_67 &&
      basicTree 2 67 base2_67) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_67 : Prepared 2 67 := Or.inr ⟨base2_67,init2_67⟩
def base2_68 : Nat := baseWord 2 68
theorem init2_68 : initialOK (boxAt 2 68) (cachedGrid 2 68) base2_68 = true ∧
    basicTree 2 68 base2_68 = true := by
  have h : (initialOK (boxAt 2 68) (cachedGrid 2 68) base2_68 &&
      basicTree 2 68 base2_68) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_68 : Prepared 2 68 := Or.inr ⟨base2_68,init2_68⟩
def base2_69 : Nat := baseWord 2 69
theorem init2_69 : initialOK (boxAt 2 69) (cachedGrid 2 69) base2_69 = true ∧
    basicTree 2 69 base2_69 = true := by
  have h : (initialOK (boxAt 2 69) (cachedGrid 2 69) base2_69 &&
      basicTree 2 69 base2_69) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_69 : Prepared 2 69 := Or.inr ⟨base2_69,init2_69⟩
def base2_70 : Nat := baseWord 2 70
theorem init2_70 : initialOK (boxAt 2 70) (cachedGrid 2 70) base2_70 = true ∧
    basicTree 2 70 base2_70 = true := by
  have h : (initialOK (boxAt 2 70) (cachedGrid 2 70) base2_70 &&
      basicTree 2 70 base2_70) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_70 : Prepared 2 70 := Or.inr ⟨base2_70,init2_70⟩
def base2_71 : Nat := baseWord 2 71
theorem init2_71 : initialOK (boxAt 2 71) (cachedGrid 2 71) base2_71 = true ∧
    basicTree 2 71 base2_71 = true := by
  have h : (initialOK (boxAt 2 71) (cachedGrid 2 71) base2_71 &&
      basicTree 2 71 base2_71) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_71 : Prepared 2 71 := Or.inr ⟨base2_71,init2_71⟩
def base2_72 : Nat := baseWord 2 72
theorem init2_72 : initialOK (boxAt 2 72) (cachedGrid 2 72) base2_72 = true ∧
    basicTree 2 72 base2_72 = true := by
  have h : (initialOK (boxAt 2 72) (cachedGrid 2 72) base2_72 &&
      basicTree 2 72 base2_72) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_72 : Prepared 2 72 := Or.inr ⟨base2_72,init2_72⟩
def base2_73 : Nat := baseWord 2 73
theorem init2_73 : initialOK (boxAt 2 73) (cachedGrid 2 73) base2_73 = true ∧
    basicTree 2 73 base2_73 = true := by
  have h : (initialOK (boxAt 2 73) (cachedGrid 2 73) base2_73 &&
      basicTree 2 73 base2_73) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_73 : Prepared 2 73 := Or.inr ⟨base2_73,init2_73⟩
def base2_74 : Nat := baseWord 2 74
theorem init2_74 : initialOK (boxAt 2 74) (cachedGrid 2 74) base2_74 = true ∧
    basicTree 2 74 base2_74 = true := by
  have h : (initialOK (boxAt 2 74) (cachedGrid 2 74) base2_74 &&
      basicTree 2 74 base2_74) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_74 : Prepared 2 74 := Or.inr ⟨base2_74,init2_74⟩
def base2_75 : Nat := baseWord 2 75
theorem init2_75 : initialOK (boxAt 2 75) (cachedGrid 2 75) base2_75 = true ∧
    basicTree 2 75 base2_75 = true := by
  have h : (initialOK (boxAt 2 75) (cachedGrid 2 75) base2_75 &&
      basicTree 2 75 base2_75) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_75 : Prepared 2 75 := Or.inr ⟨base2_75,init2_75⟩
def base2_76 : Nat := baseWord 2 76
theorem init2_76 : initialOK (boxAt 2 76) (cachedGrid 2 76) base2_76 = true ∧
    basicTree 2 76 base2_76 = true := by
  have h : (initialOK (boxAt 2 76) (cachedGrid 2 76) base2_76 &&
      basicTree 2 76 base2_76) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_76 : Prepared 2 76 := Or.inr ⟨base2_76,init2_76⟩
def base2_77 : Nat := baseWord 2 77
theorem init2_77 : initialOK (boxAt 2 77) (cachedGrid 2 77) base2_77 = true ∧
    basicTree 2 77 base2_77 = true := by
  have h : (initialOK (boxAt 2 77) (cachedGrid 2 77) base2_77 &&
      basicTree 2 77 base2_77) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_77 : Prepared 2 77 := Or.inr ⟨base2_77,init2_77⟩
def base2_78 : Nat := baseWord 2 78
theorem init2_78 : initialOK (boxAt 2 78) (cachedGrid 2 78) base2_78 = true ∧
    basicTree 2 78 base2_78 = true := by
  have h : (initialOK (boxAt 2 78) (cachedGrid 2 78) base2_78 &&
      basicTree 2 78 base2_78) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_78 : Prepared 2 78 := Or.inr ⟨base2_78,init2_78⟩
def base2_79 : Nat := baseWord 2 79
theorem init2_79 : initialOK (boxAt 2 79) (cachedGrid 2 79) base2_79 = true ∧
    basicTree 2 79 base2_79 = true := by
  have h : (initialOK (boxAt 2 79) (cachedGrid 2 79) base2_79 &&
      basicTree 2 79 base2_79) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_79 : Prepared 2 79 := Or.inr ⟨base2_79,init2_79⟩

end Stage8Universal.D512
