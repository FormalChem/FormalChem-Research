import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base28_64 : Nat := baseWord 28 64
theorem init28_64 : initialOK (boxAt 28 64) (cachedGrid 28 64) base28_64 = true ∧
    basicTree 28 64 base28_64 = true := by
  have h : (initialOK (boxAt 28 64) (cachedGrid 28 64) base28_64 &&
      basicTree 28 64 base28_64) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_64 : Prepared 28 64 := Or.inr ⟨base28_64,init28_64⟩
def base28_65 : Nat := baseWord 28 65
theorem init28_65 : initialOK (boxAt 28 65) (cachedGrid 28 65) base28_65 = true ∧
    basicTree 28 65 base28_65 = true := by
  have h : (initialOK (boxAt 28 65) (cachedGrid 28 65) base28_65 &&
      basicTree 28 65 base28_65) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_65 : Prepared 28 65 := Or.inr ⟨base28_65,init28_65⟩
def base28_66 : Nat := baseWord 28 66
theorem init28_66 : initialOK (boxAt 28 66) (cachedGrid 28 66) base28_66 = true ∧
    basicTree 28 66 base28_66 = true := by
  have h : (initialOK (boxAt 28 66) (cachedGrid 28 66) base28_66 &&
      basicTree 28 66 base28_66) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_66 : Prepared 28 66 := Or.inr ⟨base28_66,init28_66⟩
def base28_67 : Nat := baseWord 28 67
theorem init28_67 : initialOK (boxAt 28 67) (cachedGrid 28 67) base28_67 = true ∧
    basicTree 28 67 base28_67 = true := by
  have h : (initialOK (boxAt 28 67) (cachedGrid 28 67) base28_67 &&
      basicTree 28 67 base28_67) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_67 : Prepared 28 67 := Or.inr ⟨base28_67,init28_67⟩
def base28_68 : Nat := baseWord 28 68
theorem init28_68 : initialOK (boxAt 28 68) (cachedGrid 28 68) base28_68 = true ∧
    basicTree 28 68 base28_68 = true := by
  have h : (initialOK (boxAt 28 68) (cachedGrid 28 68) base28_68 &&
      basicTree 28 68 base28_68) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_68 : Prepared 28 68 := Or.inr ⟨base28_68,init28_68⟩
def base28_69 : Nat := baseWord 28 69
theorem init28_69 : initialOK (boxAt 28 69) (cachedGrid 28 69) base28_69 = true ∧
    basicTree 28 69 base28_69 = true := by
  have h : (initialOK (boxAt 28 69) (cachedGrid 28 69) base28_69 &&
      basicTree 28 69 base28_69) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_69 : Prepared 28 69 := Or.inr ⟨base28_69,init28_69⟩
def base28_70 : Nat := baseWord 28 70
theorem init28_70 : initialOK (boxAt 28 70) (cachedGrid 28 70) base28_70 = true ∧
    basicTree 28 70 base28_70 = true := by
  have h : (initialOK (boxAt 28 70) (cachedGrid 28 70) base28_70 &&
      basicTree 28 70 base28_70) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_70 : Prepared 28 70 := Or.inr ⟨base28_70,init28_70⟩
def base28_71 : Nat := baseWord 28 71
theorem init28_71 : initialOK (boxAt 28 71) (cachedGrid 28 71) base28_71 = true ∧
    basicTree 28 71 base28_71 = true := by
  have h : (initialOK (boxAt 28 71) (cachedGrid 28 71) base28_71 &&
      basicTree 28 71 base28_71) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_71 : Prepared 28 71 := Or.inr ⟨base28_71,init28_71⟩
def base28_72 : Nat := baseWord 28 72
theorem init28_72 : initialOK (boxAt 28 72) (cachedGrid 28 72) base28_72 = true ∧
    basicTree 28 72 base28_72 = true := by
  have h : (initialOK (boxAt 28 72) (cachedGrid 28 72) base28_72 &&
      basicTree 28 72 base28_72) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_72 : Prepared 28 72 := Or.inr ⟨base28_72,init28_72⟩
def base28_73 : Nat := baseWord 28 73
theorem init28_73 : initialOK (boxAt 28 73) (cachedGrid 28 73) base28_73 = true ∧
    basicTree 28 73 base28_73 = true := by
  have h : (initialOK (boxAt 28 73) (cachedGrid 28 73) base28_73 &&
      basicTree 28 73 base28_73) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_73 : Prepared 28 73 := Or.inr ⟨base28_73,init28_73⟩
def base28_74 : Nat := baseWord 28 74
theorem init28_74 : initialOK (boxAt 28 74) (cachedGrid 28 74) base28_74 = true ∧
    basicTree 28 74 base28_74 = true := by
  have h : (initialOK (boxAt 28 74) (cachedGrid 28 74) base28_74 &&
      basicTree 28 74 base28_74) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_74 : Prepared 28 74 := Or.inr ⟨base28_74,init28_74⟩
def base28_75 : Nat := baseWord 28 75
theorem init28_75 : initialOK (boxAt 28 75) (cachedGrid 28 75) base28_75 = true ∧
    basicTree 28 75 base28_75 = true := by
  have h : (initialOK (boxAt 28 75) (cachedGrid 28 75) base28_75 &&
      basicTree 28 75 base28_75) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_75 : Prepared 28 75 := Or.inr ⟨base28_75,init28_75⟩
def base28_76 : Nat := baseWord 28 76
theorem init28_76 : initialOK (boxAt 28 76) (cachedGrid 28 76) base28_76 = true ∧
    basicTree 28 76 base28_76 = true := by
  have h : (initialOK (boxAt 28 76) (cachedGrid 28 76) base28_76 &&
      basicTree 28 76 base28_76) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_76 : Prepared 28 76 := Or.inr ⟨base28_76,init28_76⟩
def base28_77 : Nat := baseWord 28 77
theorem init28_77 : initialOK (boxAt 28 77) (cachedGrid 28 77) base28_77 = true ∧
    basicTree 28 77 base28_77 = true := by
  have h : (initialOK (boxAt 28 77) (cachedGrid 28 77) base28_77 &&
      basicTree 28 77 base28_77) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_77 : Prepared 28 77 := Or.inr ⟨base28_77,init28_77⟩
def base28_78 : Nat := baseWord 28 78
theorem init28_78 : initialOK (boxAt 28 78) (cachedGrid 28 78) base28_78 = true ∧
    basicTree 28 78 base28_78 = true := by
  have h : (initialOK (boxAt 28 78) (cachedGrid 28 78) base28_78 &&
      basicTree 28 78 base28_78) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_78 : Prepared 28 78 := Or.inr ⟨base28_78,init28_78⟩
def base28_79 : Nat := baseWord 28 79
theorem init28_79 : initialOK (boxAt 28 79) (cachedGrid 28 79) base28_79 = true ∧
    basicTree 28 79 base28_79 = true := by
  have h : (initialOK (boxAt 28 79) (cachedGrid 28 79) base28_79 &&
      basicTree 28 79 base28_79) = true := by
    rw [basicTree, treeAt_row 28 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep28_79 : Prepared 28 79 := Or.inr ⟨base28_79,init28_79⟩

end Stage8Universal.D512
