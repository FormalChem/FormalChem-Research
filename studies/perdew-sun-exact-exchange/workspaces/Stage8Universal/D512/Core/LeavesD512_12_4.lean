import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base12_64 : Nat := baseWord 12 64
theorem init12_64 : initialOK (boxAt 12 64) (cachedGrid 12 64) base12_64 = true ∧
    basicTree 12 64 base12_64 = true := by
  have h : (initialOK (boxAt 12 64) (cachedGrid 12 64) base12_64 &&
      basicTree 12 64 base12_64) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_64 : Prepared 12 64 := Or.inr ⟨base12_64,init12_64⟩
def base12_65 : Nat := baseWord 12 65
theorem init12_65 : initialOK (boxAt 12 65) (cachedGrid 12 65) base12_65 = true ∧
    basicTree 12 65 base12_65 = true := by
  have h : (initialOK (boxAt 12 65) (cachedGrid 12 65) base12_65 &&
      basicTree 12 65 base12_65) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_65 : Prepared 12 65 := Or.inr ⟨base12_65,init12_65⟩
def base12_66 : Nat := baseWord 12 66
theorem init12_66 : initialOK (boxAt 12 66) (cachedGrid 12 66) base12_66 = true ∧
    basicTree 12 66 base12_66 = true := by
  have h : (initialOK (boxAt 12 66) (cachedGrid 12 66) base12_66 &&
      basicTree 12 66 base12_66) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_66 : Prepared 12 66 := Or.inr ⟨base12_66,init12_66⟩
def base12_67 : Nat := baseWord 12 67
theorem init12_67 : initialOK (boxAt 12 67) (cachedGrid 12 67) base12_67 = true ∧
    basicTree 12 67 base12_67 = true := by
  have h : (initialOK (boxAt 12 67) (cachedGrid 12 67) base12_67 &&
      basicTree 12 67 base12_67) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_67 : Prepared 12 67 := Or.inr ⟨base12_67,init12_67⟩
def base12_68 : Nat := baseWord 12 68
theorem init12_68 : initialOK (boxAt 12 68) (cachedGrid 12 68) base12_68 = true ∧
    basicTree 12 68 base12_68 = true := by
  have h : (initialOK (boxAt 12 68) (cachedGrid 12 68) base12_68 &&
      basicTree 12 68 base12_68) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_68 : Prepared 12 68 := Or.inr ⟨base12_68,init12_68⟩
def base12_69 : Nat := baseWord 12 69
theorem init12_69 : initialOK (boxAt 12 69) (cachedGrid 12 69) base12_69 = true ∧
    basicTree 12 69 base12_69 = true := by
  have h : (initialOK (boxAt 12 69) (cachedGrid 12 69) base12_69 &&
      basicTree 12 69 base12_69) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_69 : Prepared 12 69 := Or.inr ⟨base12_69,init12_69⟩
def base12_70 : Nat := baseWord 12 70
theorem init12_70 : initialOK (boxAt 12 70) (cachedGrid 12 70) base12_70 = true ∧
    basicTree 12 70 base12_70 = true := by
  have h : (initialOK (boxAt 12 70) (cachedGrid 12 70) base12_70 &&
      basicTree 12 70 base12_70) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_70 : Prepared 12 70 := Or.inr ⟨base12_70,init12_70⟩
def base12_71 : Nat := baseWord 12 71
theorem init12_71 : initialOK (boxAt 12 71) (cachedGrid 12 71) base12_71 = true ∧
    basicTree 12 71 base12_71 = true := by
  have h : (initialOK (boxAt 12 71) (cachedGrid 12 71) base12_71 &&
      basicTree 12 71 base12_71) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_71 : Prepared 12 71 := Or.inr ⟨base12_71,init12_71⟩
def base12_72 : Nat := baseWord 12 72
theorem init12_72 : initialOK (boxAt 12 72) (cachedGrid 12 72) base12_72 = true ∧
    basicTree 12 72 base12_72 = true := by
  have h : (initialOK (boxAt 12 72) (cachedGrid 12 72) base12_72 &&
      basicTree 12 72 base12_72) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_72 : Prepared 12 72 := Or.inr ⟨base12_72,init12_72⟩
def base12_73 : Nat := baseWord 12 73
theorem init12_73 : initialOK (boxAt 12 73) (cachedGrid 12 73) base12_73 = true ∧
    basicTree 12 73 base12_73 = true := by
  have h : (initialOK (boxAt 12 73) (cachedGrid 12 73) base12_73 &&
      basicTree 12 73 base12_73) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_73 : Prepared 12 73 := Or.inr ⟨base12_73,init12_73⟩
def base12_74 : Nat := baseWord 12 74
theorem init12_74 : initialOK (boxAt 12 74) (cachedGrid 12 74) base12_74 = true ∧
    basicTree 12 74 base12_74 = true := by
  have h : (initialOK (boxAt 12 74) (cachedGrid 12 74) base12_74 &&
      basicTree 12 74 base12_74) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_74 : Prepared 12 74 := Or.inr ⟨base12_74,init12_74⟩
def base12_75 : Nat := baseWord 12 75
theorem init12_75 : initialOK (boxAt 12 75) (cachedGrid 12 75) base12_75 = true ∧
    basicTree 12 75 base12_75 = true := by
  have h : (initialOK (boxAt 12 75) (cachedGrid 12 75) base12_75 &&
      basicTree 12 75 base12_75) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_75 : Prepared 12 75 := Or.inr ⟨base12_75,init12_75⟩
def base12_76 : Nat := baseWord 12 76
theorem init12_76 : initialOK (boxAt 12 76) (cachedGrid 12 76) base12_76 = true ∧
    basicTree 12 76 base12_76 = true := by
  have h : (initialOK (boxAt 12 76) (cachedGrid 12 76) base12_76 &&
      basicTree 12 76 base12_76) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_76 : Prepared 12 76 := Or.inr ⟨base12_76,init12_76⟩
def base12_77 : Nat := baseWord 12 77
theorem init12_77 : initialOK (boxAt 12 77) (cachedGrid 12 77) base12_77 = true ∧
    basicTree 12 77 base12_77 = true := by
  have h : (initialOK (boxAt 12 77) (cachedGrid 12 77) base12_77 &&
      basicTree 12 77 base12_77) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_77 : Prepared 12 77 := Or.inr ⟨base12_77,init12_77⟩
def base12_78 : Nat := baseWord 12 78
theorem init12_78 : initialOK (boxAt 12 78) (cachedGrid 12 78) base12_78 = true ∧
    basicTree 12 78 base12_78 = true := by
  have h : (initialOK (boxAt 12 78) (cachedGrid 12 78) base12_78 &&
      basicTree 12 78 base12_78) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_78 : Prepared 12 78 := Or.inr ⟨base12_78,init12_78⟩
def base12_79 : Nat := baseWord 12 79
theorem init12_79 : initialOK (boxAt 12 79) (cachedGrid 12 79) base12_79 = true ∧
    basicTree 12 79 base12_79 = true := by
  have h : (initialOK (boxAt 12 79) (cachedGrid 12 79) base12_79 &&
      basicTree 12 79 base12_79) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_79 : Prepared 12 79 := Or.inr ⟨base12_79,init12_79⟩

end Stage8Universal.D512
