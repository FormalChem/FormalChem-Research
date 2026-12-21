import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_64 : Nat := baseWord 3 64
theorem init3_64 : initialOK (boxAt 3 64) (cachedGrid 3 64) base3_64 = true ∧
    basicTree 3 64 base3_64 = true := by
  have h : (initialOK (boxAt 3 64) (cachedGrid 3 64) base3_64 &&
      basicTree 3 64 base3_64) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_64 : Prepared 3 64 := Or.inr ⟨base3_64,init3_64⟩
def base3_65 : Nat := baseWord 3 65
theorem init3_65 : initialOK (boxAt 3 65) (cachedGrid 3 65) base3_65 = true ∧
    basicTree 3 65 base3_65 = true := by
  have h : (initialOK (boxAt 3 65) (cachedGrid 3 65) base3_65 &&
      basicTree 3 65 base3_65) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_65 : Prepared 3 65 := Or.inr ⟨base3_65,init3_65⟩
def base3_66 : Nat := baseWord 3 66
theorem init3_66 : initialOK (boxAt 3 66) (cachedGrid 3 66) base3_66 = true ∧
    basicTree 3 66 base3_66 = true := by
  have h : (initialOK (boxAt 3 66) (cachedGrid 3 66) base3_66 &&
      basicTree 3 66 base3_66) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_66 : Prepared 3 66 := Or.inr ⟨base3_66,init3_66⟩
def base3_67 : Nat := baseWord 3 67
theorem init3_67 : initialOK (boxAt 3 67) (cachedGrid 3 67) base3_67 = true ∧
    basicTree 3 67 base3_67 = true := by
  have h : (initialOK (boxAt 3 67) (cachedGrid 3 67) base3_67 &&
      basicTree 3 67 base3_67) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_67 : Prepared 3 67 := Or.inr ⟨base3_67,init3_67⟩
def base3_68 : Nat := baseWord 3 68
theorem init3_68 : initialOK (boxAt 3 68) (cachedGrid 3 68) base3_68 = true ∧
    basicTree 3 68 base3_68 = true := by
  have h : (initialOK (boxAt 3 68) (cachedGrid 3 68) base3_68 &&
      basicTree 3 68 base3_68) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_68 : Prepared 3 68 := Or.inr ⟨base3_68,init3_68⟩
def base3_69 : Nat := baseWord 3 69
theorem init3_69 : initialOK (boxAt 3 69) (cachedGrid 3 69) base3_69 = true ∧
    basicTree 3 69 base3_69 = true := by
  have h : (initialOK (boxAt 3 69) (cachedGrid 3 69) base3_69 &&
      basicTree 3 69 base3_69) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_69 : Prepared 3 69 := Or.inr ⟨base3_69,init3_69⟩
def base3_70 : Nat := baseWord 3 70
theorem init3_70 : initialOK (boxAt 3 70) (cachedGrid 3 70) base3_70 = true ∧
    basicTree 3 70 base3_70 = true := by
  have h : (initialOK (boxAt 3 70) (cachedGrid 3 70) base3_70 &&
      basicTree 3 70 base3_70) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_70 : Prepared 3 70 := Or.inr ⟨base3_70,init3_70⟩
def base3_71 : Nat := baseWord 3 71
theorem init3_71 : initialOK (boxAt 3 71) (cachedGrid 3 71) base3_71 = true ∧
    basicTree 3 71 base3_71 = true := by
  have h : (initialOK (boxAt 3 71) (cachedGrid 3 71) base3_71 &&
      basicTree 3 71 base3_71) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_71 : Prepared 3 71 := Or.inr ⟨base3_71,init3_71⟩
def base3_72 : Nat := baseWord 3 72
theorem init3_72 : initialOK (boxAt 3 72) (cachedGrid 3 72) base3_72 = true ∧
    basicTree 3 72 base3_72 = true := by
  have h : (initialOK (boxAt 3 72) (cachedGrid 3 72) base3_72 &&
      basicTree 3 72 base3_72) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_72 : Prepared 3 72 := Or.inr ⟨base3_72,init3_72⟩
def base3_73 : Nat := baseWord 3 73
theorem init3_73 : initialOK (boxAt 3 73) (cachedGrid 3 73) base3_73 = true ∧
    basicTree 3 73 base3_73 = true := by
  have h : (initialOK (boxAt 3 73) (cachedGrid 3 73) base3_73 &&
      basicTree 3 73 base3_73) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_73 : Prepared 3 73 := Or.inr ⟨base3_73,init3_73⟩
def base3_74 : Nat := baseWord 3 74
theorem init3_74 : initialOK (boxAt 3 74) (cachedGrid 3 74) base3_74 = true ∧
    basicTree 3 74 base3_74 = true := by
  have h : (initialOK (boxAt 3 74) (cachedGrid 3 74) base3_74 &&
      basicTree 3 74 base3_74) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_74 : Prepared 3 74 := Or.inr ⟨base3_74,init3_74⟩
def base3_75 : Nat := baseWord 3 75
theorem init3_75 : initialOK (boxAt 3 75) (cachedGrid 3 75) base3_75 = true ∧
    basicTree 3 75 base3_75 = true := by
  have h : (initialOK (boxAt 3 75) (cachedGrid 3 75) base3_75 &&
      basicTree 3 75 base3_75) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_75 : Prepared 3 75 := Or.inr ⟨base3_75,init3_75⟩
def base3_76 : Nat := baseWord 3 76
theorem init3_76 : initialOK (boxAt 3 76) (cachedGrid 3 76) base3_76 = true ∧
    basicTree 3 76 base3_76 = true := by
  have h : (initialOK (boxAt 3 76) (cachedGrid 3 76) base3_76 &&
      basicTree 3 76 base3_76) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_76 : Prepared 3 76 := Or.inr ⟨base3_76,init3_76⟩
def base3_77 : Nat := baseWord 3 77
theorem init3_77 : initialOK (boxAt 3 77) (cachedGrid 3 77) base3_77 = true ∧
    basicTree 3 77 base3_77 = true := by
  have h : (initialOK (boxAt 3 77) (cachedGrid 3 77) base3_77 &&
      basicTree 3 77 base3_77) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_77 : Prepared 3 77 := Or.inr ⟨base3_77,init3_77⟩
def base3_78 : Nat := baseWord 3 78
theorem init3_78 : initialOK (boxAt 3 78) (cachedGrid 3 78) base3_78 = true ∧
    basicTree 3 78 base3_78 = true := by
  have h : (initialOK (boxAt 3 78) (cachedGrid 3 78) base3_78 &&
      basicTree 3 78 base3_78) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_78 : Prepared 3 78 := Or.inr ⟨base3_78,init3_78⟩
def base3_79 : Nat := baseWord 3 79
theorem init3_79 : initialOK (boxAt 3 79) (cachedGrid 3 79) base3_79 = true ∧
    basicTree 3 79 base3_79 = true := by
  have h : (initialOK (boxAt 3 79) (cachedGrid 3 79) base3_79 &&
      basicTree 3 79 base3_79) = true := by
    rw [basicTree, treeAt_row 3 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep3_79 : Prepared 3 79 := Or.inr ⟨base3_79,init3_79⟩

end Stage8Universal.D512
