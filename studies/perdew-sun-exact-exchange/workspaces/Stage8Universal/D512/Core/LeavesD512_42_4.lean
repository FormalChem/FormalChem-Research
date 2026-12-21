import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base42_64 : Nat := baseWord 42 64
theorem init42_64 : initialOK (boxAt 42 64) (cachedGrid 42 64) base42_64 = true ∧
    basicTree 42 64 base42_64 = true := by
  have h : (initialOK (boxAt 42 64) (cachedGrid 42 64) base42_64 &&
      basicTree 42 64 base42_64) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_64 : Prepared 42 64 := Or.inr ⟨base42_64,init42_64⟩
def base42_65 : Nat := baseWord 42 65
theorem init42_65 : initialOK (boxAt 42 65) (cachedGrid 42 65) base42_65 = true ∧
    basicTree 42 65 base42_65 = true := by
  have h : (initialOK (boxAt 42 65) (cachedGrid 42 65) base42_65 &&
      basicTree 42 65 base42_65) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_65 : Prepared 42 65 := Or.inr ⟨base42_65,init42_65⟩
def base42_66 : Nat := baseWord 42 66
theorem init42_66 : initialOK (boxAt 42 66) (cachedGrid 42 66) base42_66 = true ∧
    basicTree 42 66 base42_66 = true := by
  have h : (initialOK (boxAt 42 66) (cachedGrid 42 66) base42_66 &&
      basicTree 42 66 base42_66) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_66 : Prepared 42 66 := Or.inr ⟨base42_66,init42_66⟩
def base42_67 : Nat := baseWord 42 67
theorem init42_67 : initialOK (boxAt 42 67) (cachedGrid 42 67) base42_67 = true ∧
    basicTree 42 67 base42_67 = true := by
  have h : (initialOK (boxAt 42 67) (cachedGrid 42 67) base42_67 &&
      basicTree 42 67 base42_67) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_67 : Prepared 42 67 := Or.inr ⟨base42_67,init42_67⟩
def base42_68 : Nat := baseWord 42 68
theorem init42_68 : initialOK (boxAt 42 68) (cachedGrid 42 68) base42_68 = true ∧
    basicTree 42 68 base42_68 = true := by
  have h : (initialOK (boxAt 42 68) (cachedGrid 42 68) base42_68 &&
      basicTree 42 68 base42_68) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_68 : Prepared 42 68 := Or.inr ⟨base42_68,init42_68⟩
def base42_69 : Nat := baseWord 42 69
theorem init42_69 : initialOK (boxAt 42 69) (cachedGrid 42 69) base42_69 = true ∧
    basicTree 42 69 base42_69 = true := by
  have h : (initialOK (boxAt 42 69) (cachedGrid 42 69) base42_69 &&
      basicTree 42 69 base42_69) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_69 : Prepared 42 69 := Or.inr ⟨base42_69,init42_69⟩
def base42_70 : Nat := baseWord 42 70
theorem init42_70 : initialOK (boxAt 42 70) (cachedGrid 42 70) base42_70 = true ∧
    basicTree 42 70 base42_70 = true := by
  have h : (initialOK (boxAt 42 70) (cachedGrid 42 70) base42_70 &&
      basicTree 42 70 base42_70) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_70 : Prepared 42 70 := Or.inr ⟨base42_70,init42_70⟩
def base42_71 : Nat := baseWord 42 71
theorem init42_71 : initialOK (boxAt 42 71) (cachedGrid 42 71) base42_71 = true ∧
    basicTree 42 71 base42_71 = true := by
  have h : (initialOK (boxAt 42 71) (cachedGrid 42 71) base42_71 &&
      basicTree 42 71 base42_71) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_71 : Prepared 42 71 := Or.inr ⟨base42_71,init42_71⟩
def base42_72 : Nat := baseWord 42 72
theorem init42_72 : initialOK (boxAt 42 72) (cachedGrid 42 72) base42_72 = true ∧
    basicTree 42 72 base42_72 = true := by
  have h : (initialOK (boxAt 42 72) (cachedGrid 42 72) base42_72 &&
      basicTree 42 72 base42_72) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_72 : Prepared 42 72 := Or.inr ⟨base42_72,init42_72⟩
def base42_73 : Nat := baseWord 42 73
theorem init42_73 : initialOK (boxAt 42 73) (cachedGrid 42 73) base42_73 = true ∧
    basicTree 42 73 base42_73 = true := by
  have h : (initialOK (boxAt 42 73) (cachedGrid 42 73) base42_73 &&
      basicTree 42 73 base42_73) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_73 : Prepared 42 73 := Or.inr ⟨base42_73,init42_73⟩
def base42_74 : Nat := baseWord 42 74
theorem init42_74 : initialOK (boxAt 42 74) (cachedGrid 42 74) base42_74 = true ∧
    basicTree 42 74 base42_74 = true := by
  have h : (initialOK (boxAt 42 74) (cachedGrid 42 74) base42_74 &&
      basicTree 42 74 base42_74) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_74 : Prepared 42 74 := Or.inr ⟨base42_74,init42_74⟩
def base42_75 : Nat := baseWord 42 75
theorem init42_75 : initialOK (boxAt 42 75) (cachedGrid 42 75) base42_75 = true ∧
    basicTree 42 75 base42_75 = true := by
  have h : (initialOK (boxAt 42 75) (cachedGrid 42 75) base42_75 &&
      basicTree 42 75 base42_75) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_75 : Prepared 42 75 := Or.inr ⟨base42_75,init42_75⟩
def base42_76 : Nat := baseWord 42 76
theorem init42_76 : initialOK (boxAt 42 76) (cachedGrid 42 76) base42_76 = true ∧
    basicTree 42 76 base42_76 = true := by
  have h : (initialOK (boxAt 42 76) (cachedGrid 42 76) base42_76 &&
      basicTree 42 76 base42_76) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_76 : Prepared 42 76 := Or.inr ⟨base42_76,init42_76⟩
def base42_77 : Nat := baseWord 42 77
theorem init42_77 : initialOK (boxAt 42 77) (cachedGrid 42 77) base42_77 = true ∧
    basicTree 42 77 base42_77 = true := by
  have h : (initialOK (boxAt 42 77) (cachedGrid 42 77) base42_77 &&
      basicTree 42 77 base42_77) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_77 : Prepared 42 77 := Or.inr ⟨base42_77,init42_77⟩
def base42_78 : Nat := baseWord 42 78
theorem init42_78 : initialOK (boxAt 42 78) (cachedGrid 42 78) base42_78 = true ∧
    basicTree 42 78 base42_78 = true := by
  have h : (initialOK (boxAt 42 78) (cachedGrid 42 78) base42_78 &&
      basicTree 42 78 base42_78) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_78 : Prepared 42 78 := Or.inr ⟨base42_78,init42_78⟩
def base42_79 : Nat := baseWord 42 79
theorem init42_79 : initialOK (boxAt 42 79) (cachedGrid 42 79) base42_79 = true ∧
    basicTree 42 79 base42_79 = true := by
  have h : (initialOK (boxAt 42 79) (cachedGrid 42 79) base42_79 &&
      basicTree 42 79 base42_79) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_79 : Prepared 42 79 := Or.inr ⟨base42_79,init42_79⟩

end Stage8Universal.D512
