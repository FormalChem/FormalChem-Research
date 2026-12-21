import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base22_64 : Nat := baseWord 22 64
theorem init22_64 : initialOK (boxAt 22 64) (cachedGrid 22 64) base22_64 = true ∧
    basicTree 22 64 base22_64 = true := by
  have h : (initialOK (boxAt 22 64) (cachedGrid 22 64) base22_64 &&
      basicTree 22 64 base22_64) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_64 : Prepared 22 64 := Or.inr ⟨base22_64,init22_64⟩
def base22_65 : Nat := baseWord 22 65
theorem init22_65 : initialOK (boxAt 22 65) (cachedGrid 22 65) base22_65 = true ∧
    basicTree 22 65 base22_65 = true := by
  have h : (initialOK (boxAt 22 65) (cachedGrid 22 65) base22_65 &&
      basicTree 22 65 base22_65) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_65 : Prepared 22 65 := Or.inr ⟨base22_65,init22_65⟩
def base22_66 : Nat := baseWord 22 66
theorem init22_66 : initialOK (boxAt 22 66) (cachedGrid 22 66) base22_66 = true ∧
    basicTree 22 66 base22_66 = true := by
  have h : (initialOK (boxAt 22 66) (cachedGrid 22 66) base22_66 &&
      basicTree 22 66 base22_66) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_66 : Prepared 22 66 := Or.inr ⟨base22_66,init22_66⟩
def base22_67 : Nat := baseWord 22 67
theorem init22_67 : initialOK (boxAt 22 67) (cachedGrid 22 67) base22_67 = true ∧
    basicTree 22 67 base22_67 = true := by
  have h : (initialOK (boxAt 22 67) (cachedGrid 22 67) base22_67 &&
      basicTree 22 67 base22_67) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_67 : Prepared 22 67 := Or.inr ⟨base22_67,init22_67⟩
def base22_68 : Nat := baseWord 22 68
theorem init22_68 : initialOK (boxAt 22 68) (cachedGrid 22 68) base22_68 = true ∧
    basicTree 22 68 base22_68 = true := by
  have h : (initialOK (boxAt 22 68) (cachedGrid 22 68) base22_68 &&
      basicTree 22 68 base22_68) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_68 : Prepared 22 68 := Or.inr ⟨base22_68,init22_68⟩
def base22_69 : Nat := baseWord 22 69
theorem init22_69 : initialOK (boxAt 22 69) (cachedGrid 22 69) base22_69 = true ∧
    basicTree 22 69 base22_69 = true := by
  have h : (initialOK (boxAt 22 69) (cachedGrid 22 69) base22_69 &&
      basicTree 22 69 base22_69) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_69 : Prepared 22 69 := Or.inr ⟨base22_69,init22_69⟩
def base22_70 : Nat := baseWord 22 70
theorem init22_70 : initialOK (boxAt 22 70) (cachedGrid 22 70) base22_70 = true ∧
    basicTree 22 70 base22_70 = true := by
  have h : (initialOK (boxAt 22 70) (cachedGrid 22 70) base22_70 &&
      basicTree 22 70 base22_70) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_70 : Prepared 22 70 := Or.inr ⟨base22_70,init22_70⟩
def base22_71 : Nat := baseWord 22 71
theorem init22_71 : initialOK (boxAt 22 71) (cachedGrid 22 71) base22_71 = true ∧
    basicTree 22 71 base22_71 = true := by
  have h : (initialOK (boxAt 22 71) (cachedGrid 22 71) base22_71 &&
      basicTree 22 71 base22_71) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_71 : Prepared 22 71 := Or.inr ⟨base22_71,init22_71⟩
def base22_72 : Nat := baseWord 22 72
theorem init22_72 : initialOK (boxAt 22 72) (cachedGrid 22 72) base22_72 = true ∧
    basicTree 22 72 base22_72 = true := by
  have h : (initialOK (boxAt 22 72) (cachedGrid 22 72) base22_72 &&
      basicTree 22 72 base22_72) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_72 : Prepared 22 72 := Or.inr ⟨base22_72,init22_72⟩
def base22_73 : Nat := baseWord 22 73
theorem init22_73 : initialOK (boxAt 22 73) (cachedGrid 22 73) base22_73 = true ∧
    basicTree 22 73 base22_73 = true := by
  have h : (initialOK (boxAt 22 73) (cachedGrid 22 73) base22_73 &&
      basicTree 22 73 base22_73) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_73 : Prepared 22 73 := Or.inr ⟨base22_73,init22_73⟩
def base22_74 : Nat := baseWord 22 74
theorem init22_74 : initialOK (boxAt 22 74) (cachedGrid 22 74) base22_74 = true ∧
    basicTree 22 74 base22_74 = true := by
  have h : (initialOK (boxAt 22 74) (cachedGrid 22 74) base22_74 &&
      basicTree 22 74 base22_74) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_74 : Prepared 22 74 := Or.inr ⟨base22_74,init22_74⟩
def base22_75 : Nat := baseWord 22 75
theorem init22_75 : initialOK (boxAt 22 75) (cachedGrid 22 75) base22_75 = true ∧
    basicTree 22 75 base22_75 = true := by
  have h : (initialOK (boxAt 22 75) (cachedGrid 22 75) base22_75 &&
      basicTree 22 75 base22_75) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_75 : Prepared 22 75 := Or.inr ⟨base22_75,init22_75⟩
def base22_76 : Nat := baseWord 22 76
theorem init22_76 : initialOK (boxAt 22 76) (cachedGrid 22 76) base22_76 = true ∧
    basicTree 22 76 base22_76 = true := by
  have h : (initialOK (boxAt 22 76) (cachedGrid 22 76) base22_76 &&
      basicTree 22 76 base22_76) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_76 : Prepared 22 76 := Or.inr ⟨base22_76,init22_76⟩
def base22_77 : Nat := baseWord 22 77
theorem init22_77 : initialOK (boxAt 22 77) (cachedGrid 22 77) base22_77 = true ∧
    basicTree 22 77 base22_77 = true := by
  have h : (initialOK (boxAt 22 77) (cachedGrid 22 77) base22_77 &&
      basicTree 22 77 base22_77) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_77 : Prepared 22 77 := Or.inr ⟨base22_77,init22_77⟩
def base22_78 : Nat := baseWord 22 78
theorem init22_78 : initialOK (boxAt 22 78) (cachedGrid 22 78) base22_78 = true ∧
    basicTree 22 78 base22_78 = true := by
  have h : (initialOK (boxAt 22 78) (cachedGrid 22 78) base22_78 &&
      basicTree 22 78 base22_78) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_78 : Prepared 22 78 := Or.inr ⟨base22_78,init22_78⟩
def base22_79 : Nat := baseWord 22 79
theorem init22_79 : initialOK (boxAt 22 79) (cachedGrid 22 79) base22_79 = true ∧
    basicTree 22 79 base22_79 = true := by
  have h : (initialOK (boxAt 22 79) (cachedGrid 22 79) base22_79 &&
      basicTree 22 79 base22_79) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_79 : Prepared 22 79 := Or.inr ⟨base22_79,init22_79⟩

end Stage8Universal.D512
