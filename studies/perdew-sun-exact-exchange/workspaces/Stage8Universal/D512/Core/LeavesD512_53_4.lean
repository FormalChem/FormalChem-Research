import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base53_64 : Nat := baseWord 53 64
theorem init53_64 : initialOK (boxAt 53 64) (cachedGrid 53 64) base53_64 = true ∧
    basicTree 53 64 base53_64 = true := by
  have h : (initialOK (boxAt 53 64) (cachedGrid 53 64) base53_64 &&
      basicTree 53 64 base53_64) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_64 : Prepared 53 64 := Or.inr ⟨base53_64,init53_64⟩
def base53_65 : Nat := baseWord 53 65
theorem init53_65 : initialOK (boxAt 53 65) (cachedGrid 53 65) base53_65 = true ∧
    basicTree 53 65 base53_65 = true := by
  have h : (initialOK (boxAt 53 65) (cachedGrid 53 65) base53_65 &&
      basicTree 53 65 base53_65) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_65 : Prepared 53 65 := Or.inr ⟨base53_65,init53_65⟩
def base53_66 : Nat := baseWord 53 66
theorem init53_66 : initialOK (boxAt 53 66) (cachedGrid 53 66) base53_66 = true ∧
    basicTree 53 66 base53_66 = true := by
  have h : (initialOK (boxAt 53 66) (cachedGrid 53 66) base53_66 &&
      basicTree 53 66 base53_66) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_66 : Prepared 53 66 := Or.inr ⟨base53_66,init53_66⟩
def base53_67 : Nat := baseWord 53 67
theorem init53_67 : initialOK (boxAt 53 67) (cachedGrid 53 67) base53_67 = true ∧
    basicTree 53 67 base53_67 = true := by
  have h : (initialOK (boxAt 53 67) (cachedGrid 53 67) base53_67 &&
      basicTree 53 67 base53_67) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_67 : Prepared 53 67 := Or.inr ⟨base53_67,init53_67⟩
def base53_68 : Nat := baseWord 53 68
theorem init53_68 : initialOK (boxAt 53 68) (cachedGrid 53 68) base53_68 = true ∧
    basicTree 53 68 base53_68 = true := by
  have h : (initialOK (boxAt 53 68) (cachedGrid 53 68) base53_68 &&
      basicTree 53 68 base53_68) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_68 : Prepared 53 68 := Or.inr ⟨base53_68,init53_68⟩
def base53_69 : Nat := baseWord 53 69
theorem init53_69 : initialOK (boxAt 53 69) (cachedGrid 53 69) base53_69 = true ∧
    basicTree 53 69 base53_69 = true := by
  have h : (initialOK (boxAt 53 69) (cachedGrid 53 69) base53_69 &&
      basicTree 53 69 base53_69) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_69 : Prepared 53 69 := Or.inr ⟨base53_69,init53_69⟩
def base53_70 : Nat := baseWord 53 70
theorem init53_70 : initialOK (boxAt 53 70) (cachedGrid 53 70) base53_70 = true ∧
    basicTree 53 70 base53_70 = true := by
  have h : (initialOK (boxAt 53 70) (cachedGrid 53 70) base53_70 &&
      basicTree 53 70 base53_70) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_70 : Prepared 53 70 := Or.inr ⟨base53_70,init53_70⟩
def base53_71 : Nat := baseWord 53 71
theorem init53_71 : initialOK (boxAt 53 71) (cachedGrid 53 71) base53_71 = true ∧
    basicTree 53 71 base53_71 = true := by
  have h : (initialOK (boxAt 53 71) (cachedGrid 53 71) base53_71 &&
      basicTree 53 71 base53_71) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_71 : Prepared 53 71 := Or.inr ⟨base53_71,init53_71⟩
def base53_72 : Nat := baseWord 53 72
theorem init53_72 : initialOK (boxAt 53 72) (cachedGrid 53 72) base53_72 = true ∧
    basicTree 53 72 base53_72 = true := by
  have h : (initialOK (boxAt 53 72) (cachedGrid 53 72) base53_72 &&
      basicTree 53 72 base53_72) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_72 : Prepared 53 72 := Or.inr ⟨base53_72,init53_72⟩
def base53_73 : Nat := baseWord 53 73
theorem init53_73 : initialOK (boxAt 53 73) (cachedGrid 53 73) base53_73 = true ∧
    basicTree 53 73 base53_73 = true := by
  have h : (initialOK (boxAt 53 73) (cachedGrid 53 73) base53_73 &&
      basicTree 53 73 base53_73) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_73 : Prepared 53 73 := Or.inr ⟨base53_73,init53_73⟩
def base53_74 : Nat := baseWord 53 74
theorem init53_74 : initialOK (boxAt 53 74) (cachedGrid 53 74) base53_74 = true ∧
    basicTree 53 74 base53_74 = true := by
  have h : (initialOK (boxAt 53 74) (cachedGrid 53 74) base53_74 &&
      basicTree 53 74 base53_74) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_74 : Prepared 53 74 := Or.inr ⟨base53_74,init53_74⟩
def base53_75 : Nat := baseWord 53 75
theorem init53_75 : initialOK (boxAt 53 75) (cachedGrid 53 75) base53_75 = true ∧
    basicTree 53 75 base53_75 = true := by
  have h : (initialOK (boxAt 53 75) (cachedGrid 53 75) base53_75 &&
      basicTree 53 75 base53_75) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_75 : Prepared 53 75 := Or.inr ⟨base53_75,init53_75⟩
def base53_76 : Nat := baseWord 53 76
theorem init53_76 : initialOK (boxAt 53 76) (cachedGrid 53 76) base53_76 = true ∧
    basicTree 53 76 base53_76 = true := by
  have h : (initialOK (boxAt 53 76) (cachedGrid 53 76) base53_76 &&
      basicTree 53 76 base53_76) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_76 : Prepared 53 76 := Or.inr ⟨base53_76,init53_76⟩
def base53_77 : Nat := baseWord 53 77
theorem init53_77 : initialOK (boxAt 53 77) (cachedGrid 53 77) base53_77 = true ∧
    basicTree 53 77 base53_77 = true := by
  have h : (initialOK (boxAt 53 77) (cachedGrid 53 77) base53_77 &&
      basicTree 53 77 base53_77) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_77 : Prepared 53 77 := Or.inr ⟨base53_77,init53_77⟩
def base53_78 : Nat := baseWord 53 78
theorem init53_78 : initialOK (boxAt 53 78) (cachedGrid 53 78) base53_78 = true ∧
    basicTree 53 78 base53_78 = true := by
  have h : (initialOK (boxAt 53 78) (cachedGrid 53 78) base53_78 &&
      basicTree 53 78 base53_78) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_78 : Prepared 53 78 := Or.inr ⟨base53_78,init53_78⟩
def base53_79 : Nat := baseWord 53 79
theorem init53_79 : initialOK (boxAt 53 79) (cachedGrid 53 79) base53_79 = true ∧
    basicTree 53 79 base53_79 = true := by
  have h : (initialOK (boxAt 53 79) (cachedGrid 53 79) base53_79 &&
      basicTree 53 79 base53_79) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_79 : Prepared 53 79 := Or.inr ⟨base53_79,init53_79⟩

end Stage8Universal.D512
