import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_64 : Nat := baseWord 4 64
theorem init4_64 : initialOK (boxAt 4 64) (cachedGrid 4 64) base4_64 = true ∧
    basicTree 4 64 base4_64 = true := by
  have h : (initialOK (boxAt 4 64) (cachedGrid 4 64) base4_64 &&
      basicTree 4 64 base4_64) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_64 : Prepared 4 64 := Or.inr ⟨base4_64,init4_64⟩
def base4_65 : Nat := baseWord 4 65
theorem init4_65 : initialOK (boxAt 4 65) (cachedGrid 4 65) base4_65 = true ∧
    basicTree 4 65 base4_65 = true := by
  have h : (initialOK (boxAt 4 65) (cachedGrid 4 65) base4_65 &&
      basicTree 4 65 base4_65) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_65 : Prepared 4 65 := Or.inr ⟨base4_65,init4_65⟩
def base4_66 : Nat := baseWord 4 66
theorem init4_66 : initialOK (boxAt 4 66) (cachedGrid 4 66) base4_66 = true ∧
    basicTree 4 66 base4_66 = true := by
  have h : (initialOK (boxAt 4 66) (cachedGrid 4 66) base4_66 &&
      basicTree 4 66 base4_66) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_66 : Prepared 4 66 := Or.inr ⟨base4_66,init4_66⟩
def base4_67 : Nat := baseWord 4 67
theorem init4_67 : initialOK (boxAt 4 67) (cachedGrid 4 67) base4_67 = true ∧
    basicTree 4 67 base4_67 = true := by
  have h : (initialOK (boxAt 4 67) (cachedGrid 4 67) base4_67 &&
      basicTree 4 67 base4_67) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_67 : Prepared 4 67 := Or.inr ⟨base4_67,init4_67⟩
def base4_68 : Nat := baseWord 4 68
theorem init4_68 : initialOK (boxAt 4 68) (cachedGrid 4 68) base4_68 = true ∧
    basicTree 4 68 base4_68 = true := by
  have h : (initialOK (boxAt 4 68) (cachedGrid 4 68) base4_68 &&
      basicTree 4 68 base4_68) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_68 : Prepared 4 68 := Or.inr ⟨base4_68,init4_68⟩
def base4_69 : Nat := baseWord 4 69
theorem init4_69 : initialOK (boxAt 4 69) (cachedGrid 4 69) base4_69 = true ∧
    basicTree 4 69 base4_69 = true := by
  have h : (initialOK (boxAt 4 69) (cachedGrid 4 69) base4_69 &&
      basicTree 4 69 base4_69) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_69 : Prepared 4 69 := Or.inr ⟨base4_69,init4_69⟩
def base4_70 : Nat := baseWord 4 70
theorem init4_70 : initialOK (boxAt 4 70) (cachedGrid 4 70) base4_70 = true ∧
    basicTree 4 70 base4_70 = true := by
  have h : (initialOK (boxAt 4 70) (cachedGrid 4 70) base4_70 &&
      basicTree 4 70 base4_70) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_70 : Prepared 4 70 := Or.inr ⟨base4_70,init4_70⟩
def base4_71 : Nat := baseWord 4 71
theorem init4_71 : initialOK (boxAt 4 71) (cachedGrid 4 71) base4_71 = true ∧
    basicTree 4 71 base4_71 = true := by
  have h : (initialOK (boxAt 4 71) (cachedGrid 4 71) base4_71 &&
      basicTree 4 71 base4_71) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_71 : Prepared 4 71 := Or.inr ⟨base4_71,init4_71⟩
def base4_72 : Nat := baseWord 4 72
theorem init4_72 : initialOK (boxAt 4 72) (cachedGrid 4 72) base4_72 = true ∧
    basicTree 4 72 base4_72 = true := by
  have h : (initialOK (boxAt 4 72) (cachedGrid 4 72) base4_72 &&
      basicTree 4 72 base4_72) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_72 : Prepared 4 72 := Or.inr ⟨base4_72,init4_72⟩
def base4_73 : Nat := baseWord 4 73
theorem init4_73 : initialOK (boxAt 4 73) (cachedGrid 4 73) base4_73 = true ∧
    basicTree 4 73 base4_73 = true := by
  have h : (initialOK (boxAt 4 73) (cachedGrid 4 73) base4_73 &&
      basicTree 4 73 base4_73) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_73 : Prepared 4 73 := Or.inr ⟨base4_73,init4_73⟩
def base4_74 : Nat := baseWord 4 74
theorem init4_74 : initialOK (boxAt 4 74) (cachedGrid 4 74) base4_74 = true ∧
    basicTree 4 74 base4_74 = true := by
  have h : (initialOK (boxAt 4 74) (cachedGrid 4 74) base4_74 &&
      basicTree 4 74 base4_74) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_74 : Prepared 4 74 := Or.inr ⟨base4_74,init4_74⟩
def base4_75 : Nat := baseWord 4 75
theorem init4_75 : initialOK (boxAt 4 75) (cachedGrid 4 75) base4_75 = true ∧
    basicTree 4 75 base4_75 = true := by
  have h : (initialOK (boxAt 4 75) (cachedGrid 4 75) base4_75 &&
      basicTree 4 75 base4_75) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_75 : Prepared 4 75 := Or.inr ⟨base4_75,init4_75⟩
def base4_76 : Nat := baseWord 4 76
theorem init4_76 : initialOK (boxAt 4 76) (cachedGrid 4 76) base4_76 = true ∧
    basicTree 4 76 base4_76 = true := by
  have h : (initialOK (boxAt 4 76) (cachedGrid 4 76) base4_76 &&
      basicTree 4 76 base4_76) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_76 : Prepared 4 76 := Or.inr ⟨base4_76,init4_76⟩
def base4_77 : Nat := baseWord 4 77
theorem init4_77 : initialOK (boxAt 4 77) (cachedGrid 4 77) base4_77 = true ∧
    basicTree 4 77 base4_77 = true := by
  have h : (initialOK (boxAt 4 77) (cachedGrid 4 77) base4_77 &&
      basicTree 4 77 base4_77) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_77 : Prepared 4 77 := Or.inr ⟨base4_77,init4_77⟩
def base4_78 : Nat := baseWord 4 78
theorem init4_78 : initialOK (boxAt 4 78) (cachedGrid 4 78) base4_78 = true ∧
    basicTree 4 78 base4_78 = true := by
  have h : (initialOK (boxAt 4 78) (cachedGrid 4 78) base4_78 &&
      basicTree 4 78 base4_78) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_78 : Prepared 4 78 := Or.inr ⟨base4_78,init4_78⟩
def base4_79 : Nat := baseWord 4 79
theorem init4_79 : initialOK (boxAt 4 79) (cachedGrid 4 79) base4_79 = true ∧
    basicTree 4 79 base4_79 = true := by
  have h : (initialOK (boxAt 4 79) (cachedGrid 4 79) base4_79 &&
      basicTree 4 79 base4_79) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_79 : Prepared 4 79 := Or.inr ⟨base4_79,init4_79⟩

end Stage8Universal.D512
