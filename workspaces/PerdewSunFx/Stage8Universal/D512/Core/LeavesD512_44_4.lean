import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base44_64 : Nat := baseWord 44 64
theorem init44_64 : initialOK (boxAt 44 64) (cachedGrid 44 64) base44_64 = true ∧
    basicTree 44 64 base44_64 = true := by
  have h : (initialOK (boxAt 44 64) (cachedGrid 44 64) base44_64 &&
      basicTree 44 64 base44_64) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_64 : Prepared 44 64 := Or.inr ⟨base44_64,init44_64⟩
def base44_65 : Nat := baseWord 44 65
theorem init44_65 : initialOK (boxAt 44 65) (cachedGrid 44 65) base44_65 = true ∧
    basicTree 44 65 base44_65 = true := by
  have h : (initialOK (boxAt 44 65) (cachedGrid 44 65) base44_65 &&
      basicTree 44 65 base44_65) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_65 : Prepared 44 65 := Or.inr ⟨base44_65,init44_65⟩
def base44_66 : Nat := baseWord 44 66
theorem init44_66 : initialOK (boxAt 44 66) (cachedGrid 44 66) base44_66 = true ∧
    basicTree 44 66 base44_66 = true := by
  have h : (initialOK (boxAt 44 66) (cachedGrid 44 66) base44_66 &&
      basicTree 44 66 base44_66) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_66 : Prepared 44 66 := Or.inr ⟨base44_66,init44_66⟩
def base44_67 : Nat := baseWord 44 67
theorem init44_67 : initialOK (boxAt 44 67) (cachedGrid 44 67) base44_67 = true ∧
    basicTree 44 67 base44_67 = true := by
  have h : (initialOK (boxAt 44 67) (cachedGrid 44 67) base44_67 &&
      basicTree 44 67 base44_67) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_67 : Prepared 44 67 := Or.inr ⟨base44_67,init44_67⟩
def base44_68 : Nat := baseWord 44 68
theorem init44_68 : initialOK (boxAt 44 68) (cachedGrid 44 68) base44_68 = true ∧
    basicTree 44 68 base44_68 = true := by
  have h : (initialOK (boxAt 44 68) (cachedGrid 44 68) base44_68 &&
      basicTree 44 68 base44_68) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_68 : Prepared 44 68 := Or.inr ⟨base44_68,init44_68⟩
def base44_69 : Nat := baseWord 44 69
theorem init44_69 : initialOK (boxAt 44 69) (cachedGrid 44 69) base44_69 = true ∧
    basicTree 44 69 base44_69 = true := by
  have h : (initialOK (boxAt 44 69) (cachedGrid 44 69) base44_69 &&
      basicTree 44 69 base44_69) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_69 : Prepared 44 69 := Or.inr ⟨base44_69,init44_69⟩
def base44_70 : Nat := baseWord 44 70
theorem init44_70 : initialOK (boxAt 44 70) (cachedGrid 44 70) base44_70 = true ∧
    basicTree 44 70 base44_70 = true := by
  have h : (initialOK (boxAt 44 70) (cachedGrid 44 70) base44_70 &&
      basicTree 44 70 base44_70) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_70 : Prepared 44 70 := Or.inr ⟨base44_70,init44_70⟩
def base44_71 : Nat := baseWord 44 71
theorem init44_71 : initialOK (boxAt 44 71) (cachedGrid 44 71) base44_71 = true ∧
    basicTree 44 71 base44_71 = true := by
  have h : (initialOK (boxAt 44 71) (cachedGrid 44 71) base44_71 &&
      basicTree 44 71 base44_71) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_71 : Prepared 44 71 := Or.inr ⟨base44_71,init44_71⟩
def base44_72 : Nat := baseWord 44 72
theorem init44_72 : initialOK (boxAt 44 72) (cachedGrid 44 72) base44_72 = true ∧
    basicTree 44 72 base44_72 = true := by
  have h : (initialOK (boxAt 44 72) (cachedGrid 44 72) base44_72 &&
      basicTree 44 72 base44_72) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_72 : Prepared 44 72 := Or.inr ⟨base44_72,init44_72⟩
def base44_73 : Nat := baseWord 44 73
theorem init44_73 : initialOK (boxAt 44 73) (cachedGrid 44 73) base44_73 = true ∧
    basicTree 44 73 base44_73 = true := by
  have h : (initialOK (boxAt 44 73) (cachedGrid 44 73) base44_73 &&
      basicTree 44 73 base44_73) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_73 : Prepared 44 73 := Or.inr ⟨base44_73,init44_73⟩
def base44_74 : Nat := baseWord 44 74
theorem init44_74 : initialOK (boxAt 44 74) (cachedGrid 44 74) base44_74 = true ∧
    basicTree 44 74 base44_74 = true := by
  have h : (initialOK (boxAt 44 74) (cachedGrid 44 74) base44_74 &&
      basicTree 44 74 base44_74) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_74 : Prepared 44 74 := Or.inr ⟨base44_74,init44_74⟩
def base44_75 : Nat := baseWord 44 75
theorem init44_75 : initialOK (boxAt 44 75) (cachedGrid 44 75) base44_75 = true ∧
    basicTree 44 75 base44_75 = true := by
  have h : (initialOK (boxAt 44 75) (cachedGrid 44 75) base44_75 &&
      basicTree 44 75 base44_75) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_75 : Prepared 44 75 := Or.inr ⟨base44_75,init44_75⟩
def base44_76 : Nat := baseWord 44 76
theorem init44_76 : initialOK (boxAt 44 76) (cachedGrid 44 76) base44_76 = true ∧
    basicTree 44 76 base44_76 = true := by
  have h : (initialOK (boxAt 44 76) (cachedGrid 44 76) base44_76 &&
      basicTree 44 76 base44_76) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_76 : Prepared 44 76 := Or.inr ⟨base44_76,init44_76⟩
def base44_77 : Nat := baseWord 44 77
theorem init44_77 : initialOK (boxAt 44 77) (cachedGrid 44 77) base44_77 = true ∧
    basicTree 44 77 base44_77 = true := by
  have h : (initialOK (boxAt 44 77) (cachedGrid 44 77) base44_77 &&
      basicTree 44 77 base44_77) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_77 : Prepared 44 77 := Or.inr ⟨base44_77,init44_77⟩
def base44_78 : Nat := baseWord 44 78
theorem init44_78 : initialOK (boxAt 44 78) (cachedGrid 44 78) base44_78 = true ∧
    basicTree 44 78 base44_78 = true := by
  have h : (initialOK (boxAt 44 78) (cachedGrid 44 78) base44_78 &&
      basicTree 44 78 base44_78) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_78 : Prepared 44 78 := Or.inr ⟨base44_78,init44_78⟩
def base44_79 : Nat := baseWord 44 79
theorem init44_79 : initialOK (boxAt 44 79) (cachedGrid 44 79) base44_79 = true ∧
    basicTree 44 79 base44_79 = true := by
  have h : (initialOK (boxAt 44 79) (cachedGrid 44 79) base44_79 &&
      basicTree 44 79 base44_79) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_79 : Prepared 44 79 := Or.inr ⟨base44_79,init44_79⟩

end Stage8Universal.D512
