import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base25_64 : Nat := baseWord 25 64
theorem init25_64 : initialOK (boxAt 25 64) (cachedGrid 25 64) base25_64 = true ∧
    basicTree 25 64 base25_64 = true := by
  have h : (initialOK (boxAt 25 64) (cachedGrid 25 64) base25_64 &&
      basicTree 25 64 base25_64) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 64 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_64 : Prepared 25 64 := Or.inr ⟨base25_64,init25_64⟩
def base25_65 : Nat := baseWord 25 65
theorem init25_65 : initialOK (boxAt 25 65) (cachedGrid 25 65) base25_65 = true ∧
    basicTree 25 65 base25_65 = true := by
  have h : (initialOK (boxAt 25 65) (cachedGrid 25 65) base25_65 &&
      basicTree 25 65 base25_65) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 65 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_65 : Prepared 25 65 := Or.inr ⟨base25_65,init25_65⟩
def base25_66 : Nat := baseWord 25 66
theorem init25_66 : initialOK (boxAt 25 66) (cachedGrid 25 66) base25_66 = true ∧
    basicTree 25 66 base25_66 = true := by
  have h : (initialOK (boxAt 25 66) (cachedGrid 25 66) base25_66 &&
      basicTree 25 66 base25_66) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 66 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_66 : Prepared 25 66 := Or.inr ⟨base25_66,init25_66⟩
def base25_67 : Nat := baseWord 25 67
theorem init25_67 : initialOK (boxAt 25 67) (cachedGrid 25 67) base25_67 = true ∧
    basicTree 25 67 base25_67 = true := by
  have h : (initialOK (boxAt 25 67) (cachedGrid 25 67) base25_67 &&
      basicTree 25 67 base25_67) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 67 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_67 : Prepared 25 67 := Or.inr ⟨base25_67,init25_67⟩
def base25_68 : Nat := baseWord 25 68
theorem init25_68 : initialOK (boxAt 25 68) (cachedGrid 25 68) base25_68 = true ∧
    basicTree 25 68 base25_68 = true := by
  have h : (initialOK (boxAt 25 68) (cachedGrid 25 68) base25_68 &&
      basicTree 25 68 base25_68) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 68 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_68 : Prepared 25 68 := Or.inr ⟨base25_68,init25_68⟩
def base25_69 : Nat := baseWord 25 69
theorem init25_69 : initialOK (boxAt 25 69) (cachedGrid 25 69) base25_69 = true ∧
    basicTree 25 69 base25_69 = true := by
  have h : (initialOK (boxAt 25 69) (cachedGrid 25 69) base25_69 &&
      basicTree 25 69 base25_69) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 69 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_69 : Prepared 25 69 := Or.inr ⟨base25_69,init25_69⟩
def base25_70 : Nat := baseWord 25 70
theorem init25_70 : initialOK (boxAt 25 70) (cachedGrid 25 70) base25_70 = true ∧
    basicTree 25 70 base25_70 = true := by
  have h : (initialOK (boxAt 25 70) (cachedGrid 25 70) base25_70 &&
      basicTree 25 70 base25_70) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 70 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_70 : Prepared 25 70 := Or.inr ⟨base25_70,init25_70⟩
def base25_71 : Nat := baseWord 25 71
theorem init25_71 : initialOK (boxAt 25 71) (cachedGrid 25 71) base25_71 = true ∧
    basicTree 25 71 base25_71 = true := by
  have h : (initialOK (boxAt 25 71) (cachedGrid 25 71) base25_71 &&
      basicTree 25 71 base25_71) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 71 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_71 : Prepared 25 71 := Or.inr ⟨base25_71,init25_71⟩
def base25_72 : Nat := baseWord 25 72
theorem init25_72 : initialOK (boxAt 25 72) (cachedGrid 25 72) base25_72 = true ∧
    basicTree 25 72 base25_72 = true := by
  have h : (initialOK (boxAt 25 72) (cachedGrid 25 72) base25_72 &&
      basicTree 25 72 base25_72) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 72 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_72 : Prepared 25 72 := Or.inr ⟨base25_72,init25_72⟩
def base25_73 : Nat := baseWord 25 73
theorem init25_73 : initialOK (boxAt 25 73) (cachedGrid 25 73) base25_73 = true ∧
    basicTree 25 73 base25_73 = true := by
  have h : (initialOK (boxAt 25 73) (cachedGrid 25 73) base25_73 &&
      basicTree 25 73 base25_73) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 73 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_73 : Prepared 25 73 := Or.inr ⟨base25_73,init25_73⟩
def base25_74 : Nat := baseWord 25 74
theorem init25_74 : initialOK (boxAt 25 74) (cachedGrid 25 74) base25_74 = true ∧
    basicTree 25 74 base25_74 = true := by
  have h : (initialOK (boxAt 25 74) (cachedGrid 25 74) base25_74 &&
      basicTree 25 74 base25_74) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 74 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_74 : Prepared 25 74 := Or.inr ⟨base25_74,init25_74⟩
def base25_75 : Nat := baseWord 25 75
theorem init25_75 : initialOK (boxAt 25 75) (cachedGrid 25 75) base25_75 = true ∧
    basicTree 25 75 base25_75 = true := by
  have h : (initialOK (boxAt 25 75) (cachedGrid 25 75) base25_75 &&
      basicTree 25 75 base25_75) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 75 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_75 : Prepared 25 75 := Or.inr ⟨base25_75,init25_75⟩
def base25_76 : Nat := baseWord 25 76
theorem init25_76 : initialOK (boxAt 25 76) (cachedGrid 25 76) base25_76 = true ∧
    basicTree 25 76 base25_76 = true := by
  have h : (initialOK (boxAt 25 76) (cachedGrid 25 76) base25_76 &&
      basicTree 25 76 base25_76) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 76 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_76 : Prepared 25 76 := Or.inr ⟨base25_76,init25_76⟩
def base25_77 : Nat := baseWord 25 77
theorem init25_77 : initialOK (boxAt 25 77) (cachedGrid 25 77) base25_77 = true ∧
    basicTree 25 77 base25_77 = true := by
  have h : (initialOK (boxAt 25 77) (cachedGrid 25 77) base25_77 &&
      basicTree 25 77 base25_77) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 77 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_77 : Prepared 25 77 := Or.inr ⟨base25_77,init25_77⟩
def base25_78 : Nat := baseWord 25 78
theorem init25_78 : initialOK (boxAt 25 78) (cachedGrid 25 78) base25_78 = true ∧
    basicTree 25 78 base25_78 = true := by
  have h : (initialOK (boxAt 25 78) (cachedGrid 25 78) base25_78 &&
      basicTree 25 78 base25_78) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 78 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_78 : Prepared 25 78 := Or.inr ⟨base25_78,init25_78⟩
def base25_79 : Nat := baseWord 25 79
theorem init25_79 : initialOK (boxAt 25 79) (cachedGrid 25 79) base25_79 = true ∧
    basicTree 25 79 base25_79 = true := by
  have h : (initialOK (boxAt 25 79) (cachedGrid 25 79) base25_79 &&
      basicTree 25 79 base25_79) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 79 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_79 : Prepared 25 79 := Or.inr ⟨base25_79,init25_79⟩

end Stage8Universal.D512
