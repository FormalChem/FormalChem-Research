import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_64 : Nat := baseWord 0 64
theorem init0_64 : initialOK (boxAt 0 64) (cachedGrid 0 64) base0_64 = true ∧
    basicTree 0 64 base0_64 = true := by
  have h : (initialOK (boxAt 0 64) (cachedGrid 0 64) base0_64 &&
      basicTree 0 64 base0_64) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_64 : Prepared 0 64 := Or.inr ⟨base0_64,init0_64⟩
def base0_65 : Nat := baseWord 0 65
theorem init0_65 : initialOK (boxAt 0 65) (cachedGrid 0 65) base0_65 = true ∧
    basicTree 0 65 base0_65 = true := by
  have h : (initialOK (boxAt 0 65) (cachedGrid 0 65) base0_65 &&
      basicTree 0 65 base0_65) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_65 : Prepared 0 65 := Or.inr ⟨base0_65,init0_65⟩
def base0_66 : Nat := baseWord 0 66
theorem init0_66 : initialOK (boxAt 0 66) (cachedGrid 0 66) base0_66 = true ∧
    basicTree 0 66 base0_66 = true := by
  have h : (initialOK (boxAt 0 66) (cachedGrid 0 66) base0_66 &&
      basicTree 0 66 base0_66) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_66 : Prepared 0 66 := Or.inr ⟨base0_66,init0_66⟩
def base0_67 : Nat := baseWord 0 67
theorem init0_67 : initialOK (boxAt 0 67) (cachedGrid 0 67) base0_67 = true ∧
    basicTree 0 67 base0_67 = true := by
  have h : (initialOK (boxAt 0 67) (cachedGrid 0 67) base0_67 &&
      basicTree 0 67 base0_67) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_67 : Prepared 0 67 := Or.inr ⟨base0_67,init0_67⟩
def base0_68 : Nat := baseWord 0 68
theorem init0_68 : initialOK (boxAt 0 68) (cachedGrid 0 68) base0_68 = true ∧
    basicTree 0 68 base0_68 = true := by
  have h : (initialOK (boxAt 0 68) (cachedGrid 0 68) base0_68 &&
      basicTree 0 68 base0_68) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_68 : Prepared 0 68 := Or.inr ⟨base0_68,init0_68⟩
def base0_69 : Nat := baseWord 0 69
theorem init0_69 : initialOK (boxAt 0 69) (cachedGrid 0 69) base0_69 = true ∧
    basicTree 0 69 base0_69 = true := by
  have h : (initialOK (boxAt 0 69) (cachedGrid 0 69) base0_69 &&
      basicTree 0 69 base0_69) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_69 : Prepared 0 69 := Or.inr ⟨base0_69,init0_69⟩
def base0_70 : Nat := baseWord 0 70
theorem init0_70 : initialOK (boxAt 0 70) (cachedGrid 0 70) base0_70 = true ∧
    basicTree 0 70 base0_70 = true := by
  have h : (initialOK (boxAt 0 70) (cachedGrid 0 70) base0_70 &&
      basicTree 0 70 base0_70) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_70 : Prepared 0 70 := Or.inr ⟨base0_70,init0_70⟩
def base0_71 : Nat := baseWord 0 71
theorem init0_71 : initialOK (boxAt 0 71) (cachedGrid 0 71) base0_71 = true ∧
    basicTree 0 71 base0_71 = true := by
  have h : (initialOK (boxAt 0 71) (cachedGrid 0 71) base0_71 &&
      basicTree 0 71 base0_71) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_71 : Prepared 0 71 := Or.inr ⟨base0_71,init0_71⟩
def base0_72 : Nat := baseWord 0 72
theorem init0_72 : initialOK (boxAt 0 72) (cachedGrid 0 72) base0_72 = true ∧
    basicTree 0 72 base0_72 = true := by
  have h : (initialOK (boxAt 0 72) (cachedGrid 0 72) base0_72 &&
      basicTree 0 72 base0_72) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_72 : Prepared 0 72 := Or.inr ⟨base0_72,init0_72⟩
def base0_73 : Nat := baseWord 0 73
theorem init0_73 : initialOK (boxAt 0 73) (cachedGrid 0 73) base0_73 = true ∧
    basicTree 0 73 base0_73 = true := by
  have h : (initialOK (boxAt 0 73) (cachedGrid 0 73) base0_73 &&
      basicTree 0 73 base0_73) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_73 : Prepared 0 73 := Or.inr ⟨base0_73,init0_73⟩
def base0_74 : Nat := baseWord 0 74
theorem init0_74 : initialOK (boxAt 0 74) (cachedGrid 0 74) base0_74 = true ∧
    basicTree 0 74 base0_74 = true := by
  have h : (initialOK (boxAt 0 74) (cachedGrid 0 74) base0_74 &&
      basicTree 0 74 base0_74) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_74 : Prepared 0 74 := Or.inr ⟨base0_74,init0_74⟩
def base0_75 : Nat := baseWord 0 75
theorem init0_75 : initialOK (boxAt 0 75) (cachedGrid 0 75) base0_75 = true ∧
    basicTree 0 75 base0_75 = true := by
  have h : (initialOK (boxAt 0 75) (cachedGrid 0 75) base0_75 &&
      basicTree 0 75 base0_75) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_75 : Prepared 0 75 := Or.inr ⟨base0_75,init0_75⟩
def base0_76 : Nat := baseWord 0 76
theorem init0_76 : initialOK (boxAt 0 76) (cachedGrid 0 76) base0_76 = true ∧
    basicTree 0 76 base0_76 = true := by
  have h : (initialOK (boxAt 0 76) (cachedGrid 0 76) base0_76 &&
      basicTree 0 76 base0_76) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_76 : Prepared 0 76 := Or.inr ⟨base0_76,init0_76⟩
def base0_77 : Nat := baseWord 0 77
theorem init0_77 : initialOK (boxAt 0 77) (cachedGrid 0 77) base0_77 = true ∧
    basicTree 0 77 base0_77 = true := by
  have h : (initialOK (boxAt 0 77) (cachedGrid 0 77) base0_77 &&
      basicTree 0 77 base0_77) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_77 : Prepared 0 77 := Or.inr ⟨base0_77,init0_77⟩
def base0_78 : Nat := baseWord 0 78
theorem init0_78 : initialOK (boxAt 0 78) (cachedGrid 0 78) base0_78 = true ∧
    basicTree 0 78 base0_78 = true := by
  have h : (initialOK (boxAt 0 78) (cachedGrid 0 78) base0_78 &&
      basicTree 0 78 base0_78) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_78 : Prepared 0 78 := Or.inr ⟨base0_78,init0_78⟩
def base0_79 : Nat := baseWord 0 79
theorem init0_79 : initialOK (boxAt 0 79) (cachedGrid 0 79) base0_79 = true ∧
    basicTree 0 79 base0_79 = true := by
  have h : (initialOK (boxAt 0 79) (cachedGrid 0 79) base0_79 &&
      basicTree 0 79 base0_79) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_79 : Prepared 0 79 := Or.inr ⟨base0_79,init0_79⟩

end Stage8Universal.D512
