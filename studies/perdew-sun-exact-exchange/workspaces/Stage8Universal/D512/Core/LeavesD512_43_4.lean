import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base43_64 : Nat := baseWord 43 64
theorem init43_64 : initialOK (boxAt 43 64) (cachedGrid 43 64) base43_64 = true ∧
    basicTree 43 64 base43_64 = true := by
  have h : (initialOK (boxAt 43 64) (cachedGrid 43 64) base43_64 &&
      basicTree 43 64 base43_64) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_64 : Prepared 43 64 := Or.inr ⟨base43_64,init43_64⟩
def base43_65 : Nat := baseWord 43 65
theorem init43_65 : initialOK (boxAt 43 65) (cachedGrid 43 65) base43_65 = true ∧
    basicTree 43 65 base43_65 = true := by
  have h : (initialOK (boxAt 43 65) (cachedGrid 43 65) base43_65 &&
      basicTree 43 65 base43_65) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_65 : Prepared 43 65 := Or.inr ⟨base43_65,init43_65⟩
def base43_66 : Nat := baseWord 43 66
theorem init43_66 : initialOK (boxAt 43 66) (cachedGrid 43 66) base43_66 = true ∧
    basicTree 43 66 base43_66 = true := by
  have h : (initialOK (boxAt 43 66) (cachedGrid 43 66) base43_66 &&
      basicTree 43 66 base43_66) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_66 : Prepared 43 66 := Or.inr ⟨base43_66,init43_66⟩
def base43_67 : Nat := baseWord 43 67
theorem init43_67 : initialOK (boxAt 43 67) (cachedGrid 43 67) base43_67 = true ∧
    basicTree 43 67 base43_67 = true := by
  have h : (initialOK (boxAt 43 67) (cachedGrid 43 67) base43_67 &&
      basicTree 43 67 base43_67) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_67 : Prepared 43 67 := Or.inr ⟨base43_67,init43_67⟩
def base43_68 : Nat := baseWord 43 68
theorem init43_68 : initialOK (boxAt 43 68) (cachedGrid 43 68) base43_68 = true ∧
    basicTree 43 68 base43_68 = true := by
  have h : (initialOK (boxAt 43 68) (cachedGrid 43 68) base43_68 &&
      basicTree 43 68 base43_68) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_68 : Prepared 43 68 := Or.inr ⟨base43_68,init43_68⟩
def base43_69 : Nat := baseWord 43 69
theorem init43_69 : initialOK (boxAt 43 69) (cachedGrid 43 69) base43_69 = true ∧
    basicTree 43 69 base43_69 = true := by
  have h : (initialOK (boxAt 43 69) (cachedGrid 43 69) base43_69 &&
      basicTree 43 69 base43_69) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_69 : Prepared 43 69 := Or.inr ⟨base43_69,init43_69⟩
def base43_70 : Nat := baseWord 43 70
theorem init43_70 : initialOK (boxAt 43 70) (cachedGrid 43 70) base43_70 = true ∧
    basicTree 43 70 base43_70 = true := by
  have h : (initialOK (boxAt 43 70) (cachedGrid 43 70) base43_70 &&
      basicTree 43 70 base43_70) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_70 : Prepared 43 70 := Or.inr ⟨base43_70,init43_70⟩
def base43_71 : Nat := baseWord 43 71
theorem init43_71 : initialOK (boxAt 43 71) (cachedGrid 43 71) base43_71 = true ∧
    basicTree 43 71 base43_71 = true := by
  have h : (initialOK (boxAt 43 71) (cachedGrid 43 71) base43_71 &&
      basicTree 43 71 base43_71) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_71 : Prepared 43 71 := Or.inr ⟨base43_71,init43_71⟩
def base43_72 : Nat := baseWord 43 72
theorem init43_72 : initialOK (boxAt 43 72) (cachedGrid 43 72) base43_72 = true ∧
    basicTree 43 72 base43_72 = true := by
  have h : (initialOK (boxAt 43 72) (cachedGrid 43 72) base43_72 &&
      basicTree 43 72 base43_72) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_72 : Prepared 43 72 := Or.inr ⟨base43_72,init43_72⟩
def base43_73 : Nat := baseWord 43 73
theorem init43_73 : initialOK (boxAt 43 73) (cachedGrid 43 73) base43_73 = true ∧
    basicTree 43 73 base43_73 = true := by
  have h : (initialOK (boxAt 43 73) (cachedGrid 43 73) base43_73 &&
      basicTree 43 73 base43_73) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_73 : Prepared 43 73 := Or.inr ⟨base43_73,init43_73⟩
def base43_74 : Nat := baseWord 43 74
theorem init43_74 : initialOK (boxAt 43 74) (cachedGrid 43 74) base43_74 = true ∧
    basicTree 43 74 base43_74 = true := by
  have h : (initialOK (boxAt 43 74) (cachedGrid 43 74) base43_74 &&
      basicTree 43 74 base43_74) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_74 : Prepared 43 74 := Or.inr ⟨base43_74,init43_74⟩
def base43_75 : Nat := baseWord 43 75
theorem init43_75 : initialOK (boxAt 43 75) (cachedGrid 43 75) base43_75 = true ∧
    basicTree 43 75 base43_75 = true := by
  have h : (initialOK (boxAt 43 75) (cachedGrid 43 75) base43_75 &&
      basicTree 43 75 base43_75) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_75 : Prepared 43 75 := Or.inr ⟨base43_75,init43_75⟩
def base43_76 : Nat := baseWord 43 76
theorem init43_76 : initialOK (boxAt 43 76) (cachedGrid 43 76) base43_76 = true ∧
    basicTree 43 76 base43_76 = true := by
  have h : (initialOK (boxAt 43 76) (cachedGrid 43 76) base43_76 &&
      basicTree 43 76 base43_76) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_76 : Prepared 43 76 := Or.inr ⟨base43_76,init43_76⟩
def base43_77 : Nat := baseWord 43 77
theorem init43_77 : initialOK (boxAt 43 77) (cachedGrid 43 77) base43_77 = true ∧
    basicTree 43 77 base43_77 = true := by
  have h : (initialOK (boxAt 43 77) (cachedGrid 43 77) base43_77 &&
      basicTree 43 77 base43_77) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_77 : Prepared 43 77 := Or.inr ⟨base43_77,init43_77⟩
def base43_78 : Nat := baseWord 43 78
theorem init43_78 : initialOK (boxAt 43 78) (cachedGrid 43 78) base43_78 = true ∧
    basicTree 43 78 base43_78 = true := by
  have h : (initialOK (boxAt 43 78) (cachedGrid 43 78) base43_78 &&
      basicTree 43 78 base43_78) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_78 : Prepared 43 78 := Or.inr ⟨base43_78,init43_78⟩
def base43_79 : Nat := baseWord 43 79
theorem init43_79 : initialOK (boxAt 43 79) (cachedGrid 43 79) base43_79 = true ∧
    basicTree 43 79 base43_79 = true := by
  have h : (initialOK (boxAt 43 79) (cachedGrid 43 79) base43_79 &&
      basicTree 43 79 base43_79) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_79 : Prepared 43 79 := Or.inr ⟨base43_79,init43_79⟩

end Stage8Universal.D512
