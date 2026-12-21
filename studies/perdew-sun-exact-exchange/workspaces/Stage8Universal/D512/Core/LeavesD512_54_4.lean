import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base54_64 : Nat := baseWord 54 64
theorem init54_64 : initialOK (boxAt 54 64) (cachedGrid 54 64) base54_64 = true ∧
    basicTree 54 64 base54_64 = true := by
  have h : (initialOK (boxAt 54 64) (cachedGrid 54 64) base54_64 &&
      basicTree 54 64 base54_64) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_64 : Prepared 54 64 := Or.inr ⟨base54_64,init54_64⟩
def base54_65 : Nat := baseWord 54 65
theorem init54_65 : initialOK (boxAt 54 65) (cachedGrid 54 65) base54_65 = true ∧
    basicTree 54 65 base54_65 = true := by
  have h : (initialOK (boxAt 54 65) (cachedGrid 54 65) base54_65 &&
      basicTree 54 65 base54_65) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_65 : Prepared 54 65 := Or.inr ⟨base54_65,init54_65⟩
def base54_66 : Nat := baseWord 54 66
theorem init54_66 : initialOK (boxAt 54 66) (cachedGrid 54 66) base54_66 = true ∧
    basicTree 54 66 base54_66 = true := by
  have h : (initialOK (boxAt 54 66) (cachedGrid 54 66) base54_66 &&
      basicTree 54 66 base54_66) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_66 : Prepared 54 66 := Or.inr ⟨base54_66,init54_66⟩
def base54_67 : Nat := baseWord 54 67
theorem init54_67 : initialOK (boxAt 54 67) (cachedGrid 54 67) base54_67 = true ∧
    basicTree 54 67 base54_67 = true := by
  have h : (initialOK (boxAt 54 67) (cachedGrid 54 67) base54_67 &&
      basicTree 54 67 base54_67) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_67 : Prepared 54 67 := Or.inr ⟨base54_67,init54_67⟩
def base54_68 : Nat := baseWord 54 68
theorem init54_68 : initialOK (boxAt 54 68) (cachedGrid 54 68) base54_68 = true ∧
    basicTree 54 68 base54_68 = true := by
  have h : (initialOK (boxAt 54 68) (cachedGrid 54 68) base54_68 &&
      basicTree 54 68 base54_68) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_68 : Prepared 54 68 := Or.inr ⟨base54_68,init54_68⟩
def base54_69 : Nat := baseWord 54 69
theorem init54_69 : initialOK (boxAt 54 69) (cachedGrid 54 69) base54_69 = true ∧
    basicTree 54 69 base54_69 = true := by
  have h : (initialOK (boxAt 54 69) (cachedGrid 54 69) base54_69 &&
      basicTree 54 69 base54_69) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_69 : Prepared 54 69 := Or.inr ⟨base54_69,init54_69⟩
def base54_70 : Nat := baseWord 54 70
theorem init54_70 : initialOK (boxAt 54 70) (cachedGrid 54 70) base54_70 = true ∧
    basicTree 54 70 base54_70 = true := by
  have h : (initialOK (boxAt 54 70) (cachedGrid 54 70) base54_70 &&
      basicTree 54 70 base54_70) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_70 : Prepared 54 70 := Or.inr ⟨base54_70,init54_70⟩
def base54_71 : Nat := baseWord 54 71
theorem init54_71 : initialOK (boxAt 54 71) (cachedGrid 54 71) base54_71 = true ∧
    basicTree 54 71 base54_71 = true := by
  have h : (initialOK (boxAt 54 71) (cachedGrid 54 71) base54_71 &&
      basicTree 54 71 base54_71) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_71 : Prepared 54 71 := Or.inr ⟨base54_71,init54_71⟩
def base54_72 : Nat := baseWord 54 72
theorem init54_72 : initialOK (boxAt 54 72) (cachedGrid 54 72) base54_72 = true ∧
    basicTree 54 72 base54_72 = true := by
  have h : (initialOK (boxAt 54 72) (cachedGrid 54 72) base54_72 &&
      basicTree 54 72 base54_72) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_72 : Prepared 54 72 := Or.inr ⟨base54_72,init54_72⟩
def base54_73 : Nat := baseWord 54 73
theorem init54_73 : initialOK (boxAt 54 73) (cachedGrid 54 73) base54_73 = true ∧
    basicTree 54 73 base54_73 = true := by
  have h : (initialOK (boxAt 54 73) (cachedGrid 54 73) base54_73 &&
      basicTree 54 73 base54_73) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_73 : Prepared 54 73 := Or.inr ⟨base54_73,init54_73⟩
def base54_74 : Nat := baseWord 54 74
theorem init54_74 : initialOK (boxAt 54 74) (cachedGrid 54 74) base54_74 = true ∧
    basicTree 54 74 base54_74 = true := by
  have h : (initialOK (boxAt 54 74) (cachedGrid 54 74) base54_74 &&
      basicTree 54 74 base54_74) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_74 : Prepared 54 74 := Or.inr ⟨base54_74,init54_74⟩
def base54_75 : Nat := baseWord 54 75
theorem init54_75 : initialOK (boxAt 54 75) (cachedGrid 54 75) base54_75 = true ∧
    basicTree 54 75 base54_75 = true := by
  have h : (initialOK (boxAt 54 75) (cachedGrid 54 75) base54_75 &&
      basicTree 54 75 base54_75) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_75 : Prepared 54 75 := Or.inr ⟨base54_75,init54_75⟩
def base54_76 : Nat := baseWord 54 76
theorem init54_76 : initialOK (boxAt 54 76) (cachedGrid 54 76) base54_76 = true ∧
    basicTree 54 76 base54_76 = true := by
  have h : (initialOK (boxAt 54 76) (cachedGrid 54 76) base54_76 &&
      basicTree 54 76 base54_76) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_76 : Prepared 54 76 := Or.inr ⟨base54_76,init54_76⟩
def base54_77 : Nat := baseWord 54 77
theorem init54_77 : initialOK (boxAt 54 77) (cachedGrid 54 77) base54_77 = true ∧
    basicTree 54 77 base54_77 = true := by
  have h : (initialOK (boxAt 54 77) (cachedGrid 54 77) base54_77 &&
      basicTree 54 77 base54_77) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_77 : Prepared 54 77 := Or.inr ⟨base54_77,init54_77⟩
def base54_78 : Nat := baseWord 54 78
theorem init54_78 : initialOK (boxAt 54 78) (cachedGrid 54 78) base54_78 = true ∧
    basicTree 54 78 base54_78 = true := by
  have h : (initialOK (boxAt 54 78) (cachedGrid 54 78) base54_78 &&
      basicTree 54 78 base54_78) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_78 : Prepared 54 78 := Or.inr ⟨base54_78,init54_78⟩
def base54_79 : Nat := baseWord 54 79
theorem init54_79 : initialOK (boxAt 54 79) (cachedGrid 54 79) base54_79 = true ∧
    basicTree 54 79 base54_79 = true := by
  have h : (initialOK (boxAt 54 79) (cachedGrid 54 79) base54_79 &&
      basicTree 54 79 base54_79) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_79 : Prepared 54 79 := Or.inr ⟨base54_79,init54_79⟩

end Stage8Universal.D512
