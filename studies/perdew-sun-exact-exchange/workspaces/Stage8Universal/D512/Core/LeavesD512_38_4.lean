import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base38_64 : Nat := baseWord 38 64
theorem init38_64 : initialOK (boxAt 38 64) (cachedGrid 38 64) base38_64 = true ∧
    basicTree 38 64 base38_64 = true := by
  have h : (initialOK (boxAt 38 64) (cachedGrid 38 64) base38_64 &&
      basicTree 38 64 base38_64) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_64 : Prepared 38 64 := Or.inr ⟨base38_64,init38_64⟩
def base38_65 : Nat := baseWord 38 65
theorem init38_65 : initialOK (boxAt 38 65) (cachedGrid 38 65) base38_65 = true ∧
    basicTree 38 65 base38_65 = true := by
  have h : (initialOK (boxAt 38 65) (cachedGrid 38 65) base38_65 &&
      basicTree 38 65 base38_65) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_65 : Prepared 38 65 := Or.inr ⟨base38_65,init38_65⟩
def base38_66 : Nat := baseWord 38 66
theorem init38_66 : initialOK (boxAt 38 66) (cachedGrid 38 66) base38_66 = true ∧
    basicTree 38 66 base38_66 = true := by
  have h : (initialOK (boxAt 38 66) (cachedGrid 38 66) base38_66 &&
      basicTree 38 66 base38_66) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_66 : Prepared 38 66 := Or.inr ⟨base38_66,init38_66⟩
def base38_67 : Nat := baseWord 38 67
theorem init38_67 : initialOK (boxAt 38 67) (cachedGrid 38 67) base38_67 = true ∧
    basicTree 38 67 base38_67 = true := by
  have h : (initialOK (boxAt 38 67) (cachedGrid 38 67) base38_67 &&
      basicTree 38 67 base38_67) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_67 : Prepared 38 67 := Or.inr ⟨base38_67,init38_67⟩
def base38_68 : Nat := baseWord 38 68
theorem init38_68 : initialOK (boxAt 38 68) (cachedGrid 38 68) base38_68 = true ∧
    basicTree 38 68 base38_68 = true := by
  have h : (initialOK (boxAt 38 68) (cachedGrid 38 68) base38_68 &&
      basicTree 38 68 base38_68) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_68 : Prepared 38 68 := Or.inr ⟨base38_68,init38_68⟩
def base38_69 : Nat := baseWord 38 69
theorem init38_69 : initialOK (boxAt 38 69) (cachedGrid 38 69) base38_69 = true ∧
    basicTree 38 69 base38_69 = true := by
  have h : (initialOK (boxAt 38 69) (cachedGrid 38 69) base38_69 &&
      basicTree 38 69 base38_69) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_69 : Prepared 38 69 := Or.inr ⟨base38_69,init38_69⟩
def base38_70 : Nat := baseWord 38 70
theorem init38_70 : initialOK (boxAt 38 70) (cachedGrid 38 70) base38_70 = true ∧
    basicTree 38 70 base38_70 = true := by
  have h : (initialOK (boxAt 38 70) (cachedGrid 38 70) base38_70 &&
      basicTree 38 70 base38_70) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_70 : Prepared 38 70 := Or.inr ⟨base38_70,init38_70⟩
def base38_71 : Nat := baseWord 38 71
theorem init38_71 : initialOK (boxAt 38 71) (cachedGrid 38 71) base38_71 = true ∧
    basicTree 38 71 base38_71 = true := by
  have h : (initialOK (boxAt 38 71) (cachedGrid 38 71) base38_71 &&
      basicTree 38 71 base38_71) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_71 : Prepared 38 71 := Or.inr ⟨base38_71,init38_71⟩
def base38_72 : Nat := baseWord 38 72
theorem init38_72 : initialOK (boxAt 38 72) (cachedGrid 38 72) base38_72 = true ∧
    basicTree 38 72 base38_72 = true := by
  have h : (initialOK (boxAt 38 72) (cachedGrid 38 72) base38_72 &&
      basicTree 38 72 base38_72) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_72 : Prepared 38 72 := Or.inr ⟨base38_72,init38_72⟩
def base38_73 : Nat := baseWord 38 73
theorem init38_73 : initialOK (boxAt 38 73) (cachedGrid 38 73) base38_73 = true ∧
    basicTree 38 73 base38_73 = true := by
  have h : (initialOK (boxAt 38 73) (cachedGrid 38 73) base38_73 &&
      basicTree 38 73 base38_73) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_73 : Prepared 38 73 := Or.inr ⟨base38_73,init38_73⟩
def base38_74 : Nat := baseWord 38 74
theorem init38_74 : initialOK (boxAt 38 74) (cachedGrid 38 74) base38_74 = true ∧
    basicTree 38 74 base38_74 = true := by
  have h : (initialOK (boxAt 38 74) (cachedGrid 38 74) base38_74 &&
      basicTree 38 74 base38_74) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_74 : Prepared 38 74 := Or.inr ⟨base38_74,init38_74⟩
def base38_75 : Nat := baseWord 38 75
theorem init38_75 : initialOK (boxAt 38 75) (cachedGrid 38 75) base38_75 = true ∧
    basicTree 38 75 base38_75 = true := by
  have h : (initialOK (boxAt 38 75) (cachedGrid 38 75) base38_75 &&
      basicTree 38 75 base38_75) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_75 : Prepared 38 75 := Or.inr ⟨base38_75,init38_75⟩
def base38_76 : Nat := baseWord 38 76
theorem init38_76 : initialOK (boxAt 38 76) (cachedGrid 38 76) base38_76 = true ∧
    basicTree 38 76 base38_76 = true := by
  have h : (initialOK (boxAt 38 76) (cachedGrid 38 76) base38_76 &&
      basicTree 38 76 base38_76) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_76 : Prepared 38 76 := Or.inr ⟨base38_76,init38_76⟩
def base38_77 : Nat := baseWord 38 77
theorem init38_77 : initialOK (boxAt 38 77) (cachedGrid 38 77) base38_77 = true ∧
    basicTree 38 77 base38_77 = true := by
  have h : (initialOK (boxAt 38 77) (cachedGrid 38 77) base38_77 &&
      basicTree 38 77 base38_77) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_77 : Prepared 38 77 := Or.inr ⟨base38_77,init38_77⟩
def base38_78 : Nat := baseWord 38 78
theorem init38_78 : initialOK (boxAt 38 78) (cachedGrid 38 78) base38_78 = true ∧
    basicTree 38 78 base38_78 = true := by
  have h : (initialOK (boxAt 38 78) (cachedGrid 38 78) base38_78 &&
      basicTree 38 78 base38_78) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_78 : Prepared 38 78 := Or.inr ⟨base38_78,init38_78⟩
def base38_79 : Nat := baseWord 38 79
theorem init38_79 : initialOK (boxAt 38 79) (cachedGrid 38 79) base38_79 = true ∧
    basicTree 38 79 base38_79 = true := by
  have h : (initialOK (boxAt 38 79) (cachedGrid 38 79) base38_79 &&
      basicTree 38 79 base38_79) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_79 : Prepared 38 79 := Or.inr ⟨base38_79,init38_79⟩

end Stage8Universal.D512
