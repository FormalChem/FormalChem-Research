import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base48_64 : Nat := baseWord 48 64
theorem init48_64 : initialOK (boxAt 48 64) (cachedGrid 48 64) base48_64 = true ∧
    basicTree 48 64 base48_64 = true := by
  have h : (initialOK (boxAt 48 64) (cachedGrid 48 64) base48_64 &&
      basicTree 48 64 base48_64) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_64 : Prepared 48 64 := Or.inr ⟨base48_64,init48_64⟩
def base48_65 : Nat := baseWord 48 65
theorem init48_65 : initialOK (boxAt 48 65) (cachedGrid 48 65) base48_65 = true ∧
    basicTree 48 65 base48_65 = true := by
  have h : (initialOK (boxAt 48 65) (cachedGrid 48 65) base48_65 &&
      basicTree 48 65 base48_65) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_65 : Prepared 48 65 := Or.inr ⟨base48_65,init48_65⟩
def base48_66 : Nat := baseWord 48 66
theorem init48_66 : initialOK (boxAt 48 66) (cachedGrid 48 66) base48_66 = true ∧
    basicTree 48 66 base48_66 = true := by
  have h : (initialOK (boxAt 48 66) (cachedGrid 48 66) base48_66 &&
      basicTree 48 66 base48_66) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_66 : Prepared 48 66 := Or.inr ⟨base48_66,init48_66⟩
def base48_67 : Nat := baseWord 48 67
theorem init48_67 : initialOK (boxAt 48 67) (cachedGrid 48 67) base48_67 = true ∧
    basicTree 48 67 base48_67 = true := by
  have h : (initialOK (boxAt 48 67) (cachedGrid 48 67) base48_67 &&
      basicTree 48 67 base48_67) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_67 : Prepared 48 67 := Or.inr ⟨base48_67,init48_67⟩
def base48_68 : Nat := baseWord 48 68
theorem init48_68 : initialOK (boxAt 48 68) (cachedGrid 48 68) base48_68 = true ∧
    basicTree 48 68 base48_68 = true := by
  have h : (initialOK (boxAt 48 68) (cachedGrid 48 68) base48_68 &&
      basicTree 48 68 base48_68) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_68 : Prepared 48 68 := Or.inr ⟨base48_68,init48_68⟩
def base48_69 : Nat := baseWord 48 69
theorem init48_69 : initialOK (boxAt 48 69) (cachedGrid 48 69) base48_69 = true ∧
    basicTree 48 69 base48_69 = true := by
  have h : (initialOK (boxAt 48 69) (cachedGrid 48 69) base48_69 &&
      basicTree 48 69 base48_69) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_69 : Prepared 48 69 := Or.inr ⟨base48_69,init48_69⟩
def base48_70 : Nat := baseWord 48 70
theorem init48_70 : initialOK (boxAt 48 70) (cachedGrid 48 70) base48_70 = true ∧
    basicTree 48 70 base48_70 = true := by
  have h : (initialOK (boxAt 48 70) (cachedGrid 48 70) base48_70 &&
      basicTree 48 70 base48_70) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_70 : Prepared 48 70 := Or.inr ⟨base48_70,init48_70⟩
def base48_71 : Nat := baseWord 48 71
theorem init48_71 : initialOK (boxAt 48 71) (cachedGrid 48 71) base48_71 = true ∧
    basicTree 48 71 base48_71 = true := by
  have h : (initialOK (boxAt 48 71) (cachedGrid 48 71) base48_71 &&
      basicTree 48 71 base48_71) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_71 : Prepared 48 71 := Or.inr ⟨base48_71,init48_71⟩
def base48_72 : Nat := baseWord 48 72
theorem init48_72 : initialOK (boxAt 48 72) (cachedGrid 48 72) base48_72 = true ∧
    basicTree 48 72 base48_72 = true := by
  have h : (initialOK (boxAt 48 72) (cachedGrid 48 72) base48_72 &&
      basicTree 48 72 base48_72) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_72 : Prepared 48 72 := Or.inr ⟨base48_72,init48_72⟩
def base48_73 : Nat := baseWord 48 73
theorem init48_73 : initialOK (boxAt 48 73) (cachedGrid 48 73) base48_73 = true ∧
    basicTree 48 73 base48_73 = true := by
  have h : (initialOK (boxAt 48 73) (cachedGrid 48 73) base48_73 &&
      basicTree 48 73 base48_73) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_73 : Prepared 48 73 := Or.inr ⟨base48_73,init48_73⟩
def base48_74 : Nat := baseWord 48 74
theorem init48_74 : initialOK (boxAt 48 74) (cachedGrid 48 74) base48_74 = true ∧
    basicTree 48 74 base48_74 = true := by
  have h : (initialOK (boxAt 48 74) (cachedGrid 48 74) base48_74 &&
      basicTree 48 74 base48_74) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_74 : Prepared 48 74 := Or.inr ⟨base48_74,init48_74⟩
def base48_75 : Nat := baseWord 48 75
theorem init48_75 : initialOK (boxAt 48 75) (cachedGrid 48 75) base48_75 = true ∧
    basicTree 48 75 base48_75 = true := by
  have h : (initialOK (boxAt 48 75) (cachedGrid 48 75) base48_75 &&
      basicTree 48 75 base48_75) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_75 : Prepared 48 75 := Or.inr ⟨base48_75,init48_75⟩
def base48_76 : Nat := baseWord 48 76
theorem init48_76 : initialOK (boxAt 48 76) (cachedGrid 48 76) base48_76 = true ∧
    basicTree 48 76 base48_76 = true := by
  have h : (initialOK (boxAt 48 76) (cachedGrid 48 76) base48_76 &&
      basicTree 48 76 base48_76) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_76 : Prepared 48 76 := Or.inr ⟨base48_76,init48_76⟩
def base48_77 : Nat := baseWord 48 77
theorem init48_77 : initialOK (boxAt 48 77) (cachedGrid 48 77) base48_77 = true ∧
    basicTree 48 77 base48_77 = true := by
  have h : (initialOK (boxAt 48 77) (cachedGrid 48 77) base48_77 &&
      basicTree 48 77 base48_77) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_77 : Prepared 48 77 := Or.inr ⟨base48_77,init48_77⟩
def base48_78 : Nat := baseWord 48 78
theorem init48_78 : initialOK (boxAt 48 78) (cachedGrid 48 78) base48_78 = true ∧
    basicTree 48 78 base48_78 = true := by
  have h : (initialOK (boxAt 48 78) (cachedGrid 48 78) base48_78 &&
      basicTree 48 78 base48_78) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_78 : Prepared 48 78 := Or.inr ⟨base48_78,init48_78⟩
def base48_79 : Nat := baseWord 48 79
theorem init48_79 : initialOK (boxAt 48 79) (cachedGrid 48 79) base48_79 = true ∧
    basicTree 48 79 base48_79 = true := by
  have h : (initialOK (boxAt 48 79) (cachedGrid 48 79) base48_79 &&
      basicTree 48 79 base48_79) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_79 : Prepared 48 79 := Or.inr ⟨base48_79,init48_79⟩

end Stage8Universal.D512
