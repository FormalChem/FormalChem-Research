import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base52_64 : Nat := baseWord 52 64
theorem init52_64 : initialOK (boxAt 52 64) (cachedGrid 52 64) base52_64 = true ∧
    basicTree 52 64 base52_64 = true := by
  have h : (initialOK (boxAt 52 64) (cachedGrid 52 64) base52_64 &&
      basicTree 52 64 base52_64) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_64 : Prepared 52 64 := Or.inr ⟨base52_64,init52_64⟩
def base52_65 : Nat := baseWord 52 65
theorem init52_65 : initialOK (boxAt 52 65) (cachedGrid 52 65) base52_65 = true ∧
    basicTree 52 65 base52_65 = true := by
  have h : (initialOK (boxAt 52 65) (cachedGrid 52 65) base52_65 &&
      basicTree 52 65 base52_65) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_65 : Prepared 52 65 := Or.inr ⟨base52_65,init52_65⟩
def base52_66 : Nat := baseWord 52 66
theorem init52_66 : initialOK (boxAt 52 66) (cachedGrid 52 66) base52_66 = true ∧
    basicTree 52 66 base52_66 = true := by
  have h : (initialOK (boxAt 52 66) (cachedGrid 52 66) base52_66 &&
      basicTree 52 66 base52_66) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_66 : Prepared 52 66 := Or.inr ⟨base52_66,init52_66⟩
def base52_67 : Nat := baseWord 52 67
theorem init52_67 : initialOK (boxAt 52 67) (cachedGrid 52 67) base52_67 = true ∧
    basicTree 52 67 base52_67 = true := by
  have h : (initialOK (boxAt 52 67) (cachedGrid 52 67) base52_67 &&
      basicTree 52 67 base52_67) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_67 : Prepared 52 67 := Or.inr ⟨base52_67,init52_67⟩
def base52_68 : Nat := baseWord 52 68
theorem init52_68 : initialOK (boxAt 52 68) (cachedGrid 52 68) base52_68 = true ∧
    basicTree 52 68 base52_68 = true := by
  have h : (initialOK (boxAt 52 68) (cachedGrid 52 68) base52_68 &&
      basicTree 52 68 base52_68) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_68 : Prepared 52 68 := Or.inr ⟨base52_68,init52_68⟩
def base52_69 : Nat := baseWord 52 69
theorem init52_69 : initialOK (boxAt 52 69) (cachedGrid 52 69) base52_69 = true ∧
    basicTree 52 69 base52_69 = true := by
  have h : (initialOK (boxAt 52 69) (cachedGrid 52 69) base52_69 &&
      basicTree 52 69 base52_69) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_69 : Prepared 52 69 := Or.inr ⟨base52_69,init52_69⟩
def base52_70 : Nat := baseWord 52 70
theorem init52_70 : initialOK (boxAt 52 70) (cachedGrid 52 70) base52_70 = true ∧
    basicTree 52 70 base52_70 = true := by
  have h : (initialOK (boxAt 52 70) (cachedGrid 52 70) base52_70 &&
      basicTree 52 70 base52_70) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_70 : Prepared 52 70 := Or.inr ⟨base52_70,init52_70⟩
def base52_71 : Nat := baseWord 52 71
theorem init52_71 : initialOK (boxAt 52 71) (cachedGrid 52 71) base52_71 = true ∧
    basicTree 52 71 base52_71 = true := by
  have h : (initialOK (boxAt 52 71) (cachedGrid 52 71) base52_71 &&
      basicTree 52 71 base52_71) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_71 : Prepared 52 71 := Or.inr ⟨base52_71,init52_71⟩
def base52_72 : Nat := baseWord 52 72
theorem init52_72 : initialOK (boxAt 52 72) (cachedGrid 52 72) base52_72 = true ∧
    basicTree 52 72 base52_72 = true := by
  have h : (initialOK (boxAt 52 72) (cachedGrid 52 72) base52_72 &&
      basicTree 52 72 base52_72) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_72 : Prepared 52 72 := Or.inr ⟨base52_72,init52_72⟩
def base52_73 : Nat := baseWord 52 73
theorem init52_73 : initialOK (boxAt 52 73) (cachedGrid 52 73) base52_73 = true ∧
    basicTree 52 73 base52_73 = true := by
  have h : (initialOK (boxAt 52 73) (cachedGrid 52 73) base52_73 &&
      basicTree 52 73 base52_73) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_73 : Prepared 52 73 := Or.inr ⟨base52_73,init52_73⟩
def base52_74 : Nat := baseWord 52 74
theorem init52_74 : initialOK (boxAt 52 74) (cachedGrid 52 74) base52_74 = true ∧
    basicTree 52 74 base52_74 = true := by
  have h : (initialOK (boxAt 52 74) (cachedGrid 52 74) base52_74 &&
      basicTree 52 74 base52_74) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_74 : Prepared 52 74 := Or.inr ⟨base52_74,init52_74⟩
def base52_75 : Nat := baseWord 52 75
theorem init52_75 : initialOK (boxAt 52 75) (cachedGrid 52 75) base52_75 = true ∧
    basicTree 52 75 base52_75 = true := by
  have h : (initialOK (boxAt 52 75) (cachedGrid 52 75) base52_75 &&
      basicTree 52 75 base52_75) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_75 : Prepared 52 75 := Or.inr ⟨base52_75,init52_75⟩
def base52_76 : Nat := baseWord 52 76
theorem init52_76 : initialOK (boxAt 52 76) (cachedGrid 52 76) base52_76 = true ∧
    basicTree 52 76 base52_76 = true := by
  have h : (initialOK (boxAt 52 76) (cachedGrid 52 76) base52_76 &&
      basicTree 52 76 base52_76) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_76 : Prepared 52 76 := Or.inr ⟨base52_76,init52_76⟩
def base52_77 : Nat := baseWord 52 77
theorem init52_77 : initialOK (boxAt 52 77) (cachedGrid 52 77) base52_77 = true ∧
    basicTree 52 77 base52_77 = true := by
  have h : (initialOK (boxAt 52 77) (cachedGrid 52 77) base52_77 &&
      basicTree 52 77 base52_77) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_77 : Prepared 52 77 := Or.inr ⟨base52_77,init52_77⟩
def base52_78 : Nat := baseWord 52 78
theorem init52_78 : initialOK (boxAt 52 78) (cachedGrid 52 78) base52_78 = true ∧
    basicTree 52 78 base52_78 = true := by
  have h : (initialOK (boxAt 52 78) (cachedGrid 52 78) base52_78 &&
      basicTree 52 78 base52_78) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_78 : Prepared 52 78 := Or.inr ⟨base52_78,init52_78⟩
def base52_79 : Nat := baseWord 52 79
theorem init52_79 : initialOK (boxAt 52 79) (cachedGrid 52 79) base52_79 = true ∧
    basicTree 52 79 base52_79 = true := by
  have h : (initialOK (boxAt 52 79) (cachedGrid 52 79) base52_79 &&
      basicTree 52 79 base52_79) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_79 : Prepared 52 79 := Or.inr ⟨base52_79,init52_79⟩

end Stage8Universal.D512
