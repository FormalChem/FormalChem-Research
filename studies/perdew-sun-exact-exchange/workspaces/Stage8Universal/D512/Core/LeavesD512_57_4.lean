import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base57_64 : Nat := baseWord 57 64
theorem init57_64 : initialOK (boxAt 57 64) (cachedGrid 57 64) base57_64 = true ∧
    basicTree 57 64 base57_64 = true := by
  have h : (initialOK (boxAt 57 64) (cachedGrid 57 64) base57_64 &&
      basicTree 57 64 base57_64) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_64 : Prepared 57 64 := Or.inr ⟨base57_64,init57_64⟩
def base57_65 : Nat := baseWord 57 65
theorem init57_65 : initialOK (boxAt 57 65) (cachedGrid 57 65) base57_65 = true ∧
    basicTree 57 65 base57_65 = true := by
  have h : (initialOK (boxAt 57 65) (cachedGrid 57 65) base57_65 &&
      basicTree 57 65 base57_65) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_65 : Prepared 57 65 := Or.inr ⟨base57_65,init57_65⟩
def base57_66 : Nat := baseWord 57 66
theorem init57_66 : initialOK (boxAt 57 66) (cachedGrid 57 66) base57_66 = true ∧
    basicTree 57 66 base57_66 = true := by
  have h : (initialOK (boxAt 57 66) (cachedGrid 57 66) base57_66 &&
      basicTree 57 66 base57_66) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_66 : Prepared 57 66 := Or.inr ⟨base57_66,init57_66⟩
def base57_67 : Nat := baseWord 57 67
theorem init57_67 : initialOK (boxAt 57 67) (cachedGrid 57 67) base57_67 = true ∧
    basicTree 57 67 base57_67 = true := by
  have h : (initialOK (boxAt 57 67) (cachedGrid 57 67) base57_67 &&
      basicTree 57 67 base57_67) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_67 : Prepared 57 67 := Or.inr ⟨base57_67,init57_67⟩
def base57_68 : Nat := baseWord 57 68
theorem init57_68 : initialOK (boxAt 57 68) (cachedGrid 57 68) base57_68 = true ∧
    basicTree 57 68 base57_68 = true := by
  have h : (initialOK (boxAt 57 68) (cachedGrid 57 68) base57_68 &&
      basicTree 57 68 base57_68) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_68 : Prepared 57 68 := Or.inr ⟨base57_68,init57_68⟩
def base57_69 : Nat := baseWord 57 69
theorem init57_69 : initialOK (boxAt 57 69) (cachedGrid 57 69) base57_69 = true ∧
    basicTree 57 69 base57_69 = true := by
  have h : (initialOK (boxAt 57 69) (cachedGrid 57 69) base57_69 &&
      basicTree 57 69 base57_69) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_69 : Prepared 57 69 := Or.inr ⟨base57_69,init57_69⟩
def base57_70 : Nat := baseWord 57 70
theorem init57_70 : initialOK (boxAt 57 70) (cachedGrid 57 70) base57_70 = true ∧
    basicTree 57 70 base57_70 = true := by
  have h : (initialOK (boxAt 57 70) (cachedGrid 57 70) base57_70 &&
      basicTree 57 70 base57_70) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_70 : Prepared 57 70 := Or.inr ⟨base57_70,init57_70⟩
def base57_71 : Nat := baseWord 57 71
theorem init57_71 : initialOK (boxAt 57 71) (cachedGrid 57 71) base57_71 = true ∧
    basicTree 57 71 base57_71 = true := by
  have h : (initialOK (boxAt 57 71) (cachedGrid 57 71) base57_71 &&
      basicTree 57 71 base57_71) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_71 : Prepared 57 71 := Or.inr ⟨base57_71,init57_71⟩
def base57_72 : Nat := baseWord 57 72
theorem init57_72 : initialOK (boxAt 57 72) (cachedGrid 57 72) base57_72 = true ∧
    basicTree 57 72 base57_72 = true := by
  have h : (initialOK (boxAt 57 72) (cachedGrid 57 72) base57_72 &&
      basicTree 57 72 base57_72) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_72 : Prepared 57 72 := Or.inr ⟨base57_72,init57_72⟩
def base57_73 : Nat := baseWord 57 73
theorem init57_73 : initialOK (boxAt 57 73) (cachedGrid 57 73) base57_73 = true ∧
    basicTree 57 73 base57_73 = true := by
  have h : (initialOK (boxAt 57 73) (cachedGrid 57 73) base57_73 &&
      basicTree 57 73 base57_73) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_73 : Prepared 57 73 := Or.inr ⟨base57_73,init57_73⟩
def base57_74 : Nat := baseWord 57 74
theorem init57_74 : initialOK (boxAt 57 74) (cachedGrid 57 74) base57_74 = true ∧
    basicTree 57 74 base57_74 = true := by
  have h : (initialOK (boxAt 57 74) (cachedGrid 57 74) base57_74 &&
      basicTree 57 74 base57_74) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_74 : Prepared 57 74 := Or.inr ⟨base57_74,init57_74⟩
def base57_75 : Nat := baseWord 57 75
theorem init57_75 : initialOK (boxAt 57 75) (cachedGrid 57 75) base57_75 = true ∧
    basicTree 57 75 base57_75 = true := by
  have h : (initialOK (boxAt 57 75) (cachedGrid 57 75) base57_75 &&
      basicTree 57 75 base57_75) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_75 : Prepared 57 75 := Or.inr ⟨base57_75,init57_75⟩
def base57_76 : Nat := baseWord 57 76
theorem init57_76 : initialOK (boxAt 57 76) (cachedGrid 57 76) base57_76 = true ∧
    basicTree 57 76 base57_76 = true := by
  have h : (initialOK (boxAt 57 76) (cachedGrid 57 76) base57_76 &&
      basicTree 57 76 base57_76) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_76 : Prepared 57 76 := Or.inr ⟨base57_76,init57_76⟩
def base57_77 : Nat := baseWord 57 77
theorem init57_77 : initialOK (boxAt 57 77) (cachedGrid 57 77) base57_77 = true ∧
    basicTree 57 77 base57_77 = true := by
  have h : (initialOK (boxAt 57 77) (cachedGrid 57 77) base57_77 &&
      basicTree 57 77 base57_77) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_77 : Prepared 57 77 := Or.inr ⟨base57_77,init57_77⟩
def base57_78 : Nat := baseWord 57 78
theorem init57_78 : initialOK (boxAt 57 78) (cachedGrid 57 78) base57_78 = true ∧
    basicTree 57 78 base57_78 = true := by
  have h : (initialOK (boxAt 57 78) (cachedGrid 57 78) base57_78 &&
      basicTree 57 78 base57_78) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_78 : Prepared 57 78 := Or.inr ⟨base57_78,init57_78⟩
def base57_79 : Nat := baseWord 57 79
theorem init57_79 : initialOK (boxAt 57 79) (cachedGrid 57 79) base57_79 = true ∧
    basicTree 57 79 base57_79 = true := by
  have h : (initialOK (boxAt 57 79) (cachedGrid 57 79) base57_79 &&
      basicTree 57 79 base57_79) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_79 : Prepared 57 79 := Or.inr ⟨base57_79,init57_79⟩

end Stage8Universal.D512
