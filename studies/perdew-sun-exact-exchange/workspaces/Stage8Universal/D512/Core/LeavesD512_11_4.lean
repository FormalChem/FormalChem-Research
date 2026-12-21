import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_64 : Nat := baseWord 11 64
theorem init11_64 : initialOK (boxAt 11 64) (cachedGrid 11 64) base11_64 = true ∧
    basicTree 11 64 base11_64 = true := by
  have h : (initialOK (boxAt 11 64) (cachedGrid 11 64) base11_64 &&
      basicTree 11 64 base11_64) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_64 : Prepared 11 64 := Or.inr ⟨base11_64,init11_64⟩
def base11_65 : Nat := baseWord 11 65
theorem init11_65 : initialOK (boxAt 11 65) (cachedGrid 11 65) base11_65 = true ∧
    basicTree 11 65 base11_65 = true := by
  have h : (initialOK (boxAt 11 65) (cachedGrid 11 65) base11_65 &&
      basicTree 11 65 base11_65) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_65 : Prepared 11 65 := Or.inr ⟨base11_65,init11_65⟩
def base11_66 : Nat := baseWord 11 66
theorem init11_66 : initialOK (boxAt 11 66) (cachedGrid 11 66) base11_66 = true ∧
    basicTree 11 66 base11_66 = true := by
  have h : (initialOK (boxAt 11 66) (cachedGrid 11 66) base11_66 &&
      basicTree 11 66 base11_66) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_66 : Prepared 11 66 := Or.inr ⟨base11_66,init11_66⟩
def base11_67 : Nat := baseWord 11 67
theorem init11_67 : initialOK (boxAt 11 67) (cachedGrid 11 67) base11_67 = true ∧
    basicTree 11 67 base11_67 = true := by
  have h : (initialOK (boxAt 11 67) (cachedGrid 11 67) base11_67 &&
      basicTree 11 67 base11_67) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_67 : Prepared 11 67 := Or.inr ⟨base11_67,init11_67⟩
def base11_68 : Nat := baseWord 11 68
theorem init11_68 : initialOK (boxAt 11 68) (cachedGrid 11 68) base11_68 = true ∧
    basicTree 11 68 base11_68 = true := by
  have h : (initialOK (boxAt 11 68) (cachedGrid 11 68) base11_68 &&
      basicTree 11 68 base11_68) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_68 : Prepared 11 68 := Or.inr ⟨base11_68,init11_68⟩
def base11_69 : Nat := baseWord 11 69
theorem init11_69 : initialOK (boxAt 11 69) (cachedGrid 11 69) base11_69 = true ∧
    basicTree 11 69 base11_69 = true := by
  have h : (initialOK (boxAt 11 69) (cachedGrid 11 69) base11_69 &&
      basicTree 11 69 base11_69) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_69 : Prepared 11 69 := Or.inr ⟨base11_69,init11_69⟩
def base11_70 : Nat := baseWord 11 70
theorem init11_70 : initialOK (boxAt 11 70) (cachedGrid 11 70) base11_70 = true ∧
    basicTree 11 70 base11_70 = true := by
  have h : (initialOK (boxAt 11 70) (cachedGrid 11 70) base11_70 &&
      basicTree 11 70 base11_70) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_70 : Prepared 11 70 := Or.inr ⟨base11_70,init11_70⟩
def base11_71 : Nat := baseWord 11 71
theorem init11_71 : initialOK (boxAt 11 71) (cachedGrid 11 71) base11_71 = true ∧
    basicTree 11 71 base11_71 = true := by
  have h : (initialOK (boxAt 11 71) (cachedGrid 11 71) base11_71 &&
      basicTree 11 71 base11_71) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_71 : Prepared 11 71 := Or.inr ⟨base11_71,init11_71⟩
def base11_72 : Nat := baseWord 11 72
theorem init11_72 : initialOK (boxAt 11 72) (cachedGrid 11 72) base11_72 = true ∧
    basicTree 11 72 base11_72 = true := by
  have h : (initialOK (boxAt 11 72) (cachedGrid 11 72) base11_72 &&
      basicTree 11 72 base11_72) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_72 : Prepared 11 72 := Or.inr ⟨base11_72,init11_72⟩
def base11_73 : Nat := baseWord 11 73
theorem init11_73 : initialOK (boxAt 11 73) (cachedGrid 11 73) base11_73 = true ∧
    basicTree 11 73 base11_73 = true := by
  have h : (initialOK (boxAt 11 73) (cachedGrid 11 73) base11_73 &&
      basicTree 11 73 base11_73) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_73 : Prepared 11 73 := Or.inr ⟨base11_73,init11_73⟩
def base11_74 : Nat := baseWord 11 74
theorem init11_74 : initialOK (boxAt 11 74) (cachedGrid 11 74) base11_74 = true ∧
    basicTree 11 74 base11_74 = true := by
  have h : (initialOK (boxAt 11 74) (cachedGrid 11 74) base11_74 &&
      basicTree 11 74 base11_74) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_74 : Prepared 11 74 := Or.inr ⟨base11_74,init11_74⟩
def base11_75 : Nat := baseWord 11 75
theorem init11_75 : initialOK (boxAt 11 75) (cachedGrid 11 75) base11_75 = true ∧
    basicTree 11 75 base11_75 = true := by
  have h : (initialOK (boxAt 11 75) (cachedGrid 11 75) base11_75 &&
      basicTree 11 75 base11_75) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_75 : Prepared 11 75 := Or.inr ⟨base11_75,init11_75⟩
def base11_76 : Nat := baseWord 11 76
theorem init11_76 : initialOK (boxAt 11 76) (cachedGrid 11 76) base11_76 = true ∧
    basicTree 11 76 base11_76 = true := by
  have h : (initialOK (boxAt 11 76) (cachedGrid 11 76) base11_76 &&
      basicTree 11 76 base11_76) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_76 : Prepared 11 76 := Or.inr ⟨base11_76,init11_76⟩
def base11_77 : Nat := baseWord 11 77
theorem init11_77 : initialOK (boxAt 11 77) (cachedGrid 11 77) base11_77 = true ∧
    basicTree 11 77 base11_77 = true := by
  have h : (initialOK (boxAt 11 77) (cachedGrid 11 77) base11_77 &&
      basicTree 11 77 base11_77) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_77 : Prepared 11 77 := Or.inr ⟨base11_77,init11_77⟩
def base11_78 : Nat := baseWord 11 78
theorem init11_78 : initialOK (boxAt 11 78) (cachedGrid 11 78) base11_78 = true ∧
    basicTree 11 78 base11_78 = true := by
  have h : (initialOK (boxAt 11 78) (cachedGrid 11 78) base11_78 &&
      basicTree 11 78 base11_78) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_78 : Prepared 11 78 := Or.inr ⟨base11_78,init11_78⟩
def base11_79 : Nat := baseWord 11 79
theorem init11_79 : initialOK (boxAt 11 79) (cachedGrid 11 79) base11_79 = true ∧
    basicTree 11 79 base11_79 = true := by
  have h : (initialOK (boxAt 11 79) (cachedGrid 11 79) base11_79 &&
      basicTree 11 79 base11_79) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_79 : Prepared 11 79 := Or.inr ⟨base11_79,init11_79⟩

end Stage8Universal.D512
