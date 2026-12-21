import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base20_64 : Nat := baseWord 20 64
theorem init20_64 : initialOK (boxAt 20 64) (cachedGrid 20 64) base20_64 = true ∧
    basicTree 20 64 base20_64 = true := by
  have h : (initialOK (boxAt 20 64) (cachedGrid 20 64) base20_64 &&
      basicTree 20 64 base20_64) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_64 : Prepared 20 64 := Or.inr ⟨base20_64,init20_64⟩
def base20_65 : Nat := baseWord 20 65
theorem init20_65 : initialOK (boxAt 20 65) (cachedGrid 20 65) base20_65 = true ∧
    basicTree 20 65 base20_65 = true := by
  have h : (initialOK (boxAt 20 65) (cachedGrid 20 65) base20_65 &&
      basicTree 20 65 base20_65) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_65 : Prepared 20 65 := Or.inr ⟨base20_65,init20_65⟩
def base20_66 : Nat := baseWord 20 66
theorem init20_66 : initialOK (boxAt 20 66) (cachedGrid 20 66) base20_66 = true ∧
    basicTree 20 66 base20_66 = true := by
  have h : (initialOK (boxAt 20 66) (cachedGrid 20 66) base20_66 &&
      basicTree 20 66 base20_66) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_66 : Prepared 20 66 := Or.inr ⟨base20_66,init20_66⟩
def base20_67 : Nat := baseWord 20 67
theorem init20_67 : initialOK (boxAt 20 67) (cachedGrid 20 67) base20_67 = true ∧
    basicTree 20 67 base20_67 = true := by
  have h : (initialOK (boxAt 20 67) (cachedGrid 20 67) base20_67 &&
      basicTree 20 67 base20_67) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_67 : Prepared 20 67 := Or.inr ⟨base20_67,init20_67⟩
def base20_68 : Nat := baseWord 20 68
theorem init20_68 : initialOK (boxAt 20 68) (cachedGrid 20 68) base20_68 = true ∧
    basicTree 20 68 base20_68 = true := by
  have h : (initialOK (boxAt 20 68) (cachedGrid 20 68) base20_68 &&
      basicTree 20 68 base20_68) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_68 : Prepared 20 68 := Or.inr ⟨base20_68,init20_68⟩
def base20_69 : Nat := baseWord 20 69
theorem init20_69 : initialOK (boxAt 20 69) (cachedGrid 20 69) base20_69 = true ∧
    basicTree 20 69 base20_69 = true := by
  have h : (initialOK (boxAt 20 69) (cachedGrid 20 69) base20_69 &&
      basicTree 20 69 base20_69) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_69 : Prepared 20 69 := Or.inr ⟨base20_69,init20_69⟩
def base20_70 : Nat := baseWord 20 70
theorem init20_70 : initialOK (boxAt 20 70) (cachedGrid 20 70) base20_70 = true ∧
    basicTree 20 70 base20_70 = true := by
  have h : (initialOK (boxAt 20 70) (cachedGrid 20 70) base20_70 &&
      basicTree 20 70 base20_70) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_70 : Prepared 20 70 := Or.inr ⟨base20_70,init20_70⟩
def base20_71 : Nat := baseWord 20 71
theorem init20_71 : initialOK (boxAt 20 71) (cachedGrid 20 71) base20_71 = true ∧
    basicTree 20 71 base20_71 = true := by
  have h : (initialOK (boxAt 20 71) (cachedGrid 20 71) base20_71 &&
      basicTree 20 71 base20_71) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_71 : Prepared 20 71 := Or.inr ⟨base20_71,init20_71⟩
def base20_72 : Nat := baseWord 20 72
theorem init20_72 : initialOK (boxAt 20 72) (cachedGrid 20 72) base20_72 = true ∧
    basicTree 20 72 base20_72 = true := by
  have h : (initialOK (boxAt 20 72) (cachedGrid 20 72) base20_72 &&
      basicTree 20 72 base20_72) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_72 : Prepared 20 72 := Or.inr ⟨base20_72,init20_72⟩
def base20_73 : Nat := baseWord 20 73
theorem init20_73 : initialOK (boxAt 20 73) (cachedGrid 20 73) base20_73 = true ∧
    basicTree 20 73 base20_73 = true := by
  have h : (initialOK (boxAt 20 73) (cachedGrid 20 73) base20_73 &&
      basicTree 20 73 base20_73) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_73 : Prepared 20 73 := Or.inr ⟨base20_73,init20_73⟩
def base20_74 : Nat := baseWord 20 74
theorem init20_74 : initialOK (boxAt 20 74) (cachedGrid 20 74) base20_74 = true ∧
    basicTree 20 74 base20_74 = true := by
  have h : (initialOK (boxAt 20 74) (cachedGrid 20 74) base20_74 &&
      basicTree 20 74 base20_74) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_74 : Prepared 20 74 := Or.inr ⟨base20_74,init20_74⟩
def base20_75 : Nat := baseWord 20 75
theorem init20_75 : initialOK (boxAt 20 75) (cachedGrid 20 75) base20_75 = true ∧
    basicTree 20 75 base20_75 = true := by
  have h : (initialOK (boxAt 20 75) (cachedGrid 20 75) base20_75 &&
      basicTree 20 75 base20_75) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_75 : Prepared 20 75 := Or.inr ⟨base20_75,init20_75⟩
def base20_76 : Nat := baseWord 20 76
theorem init20_76 : initialOK (boxAt 20 76) (cachedGrid 20 76) base20_76 = true ∧
    basicTree 20 76 base20_76 = true := by
  have h : (initialOK (boxAt 20 76) (cachedGrid 20 76) base20_76 &&
      basicTree 20 76 base20_76) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_76 : Prepared 20 76 := Or.inr ⟨base20_76,init20_76⟩
def base20_77 : Nat := baseWord 20 77
theorem init20_77 : initialOK (boxAt 20 77) (cachedGrid 20 77) base20_77 = true ∧
    basicTree 20 77 base20_77 = true := by
  have h : (initialOK (boxAt 20 77) (cachedGrid 20 77) base20_77 &&
      basicTree 20 77 base20_77) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_77 : Prepared 20 77 := Or.inr ⟨base20_77,init20_77⟩
def base20_78 : Nat := baseWord 20 78
theorem init20_78 : initialOK (boxAt 20 78) (cachedGrid 20 78) base20_78 = true ∧
    basicTree 20 78 base20_78 = true := by
  have h : (initialOK (boxAt 20 78) (cachedGrid 20 78) base20_78 &&
      basicTree 20 78 base20_78) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_78 : Prepared 20 78 := Or.inr ⟨base20_78,init20_78⟩
def base20_79 : Nat := baseWord 20 79
theorem init20_79 : initialOK (boxAt 20 79) (cachedGrid 20 79) base20_79 = true ∧
    basicTree 20 79 base20_79 = true := by
  have h : (initialOK (boxAt 20 79) (cachedGrid 20 79) base20_79 &&
      basicTree 20 79 base20_79) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_79 : Prepared 20 79 := Or.inr ⟨base20_79,init20_79⟩

end Stage8Universal.D512
