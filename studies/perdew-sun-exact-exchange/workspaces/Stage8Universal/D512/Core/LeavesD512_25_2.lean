import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base25_32 : Nat := baseWord 25 32
theorem init25_32 : initialOK (boxAt 25 32) (cachedGrid 25 32) base25_32 = true ∧
    basicTree 25 32 base25_32 = true := by
  have h : (initialOK (boxAt 25 32) (cachedGrid 25 32) base25_32 &&
      basicTree 25 32 base25_32) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_32 : Prepared 25 32 := Or.inr ⟨base25_32,init25_32⟩
def base25_33 : Nat := baseWord 25 33
theorem init25_33 : initialOK (boxAt 25 33) (cachedGrid 25 33) base25_33 = true ∧
    basicTree 25 33 base25_33 = true := by
  have h : (initialOK (boxAt 25 33) (cachedGrid 25 33) base25_33 &&
      basicTree 25 33 base25_33) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_33 : Prepared 25 33 := Or.inr ⟨base25_33,init25_33⟩
def base25_34 : Nat := baseWord 25 34
theorem init25_34 : initialOK (boxAt 25 34) (cachedGrid 25 34) base25_34 = true ∧
    basicTree 25 34 base25_34 = true := by
  have h : (initialOK (boxAt 25 34) (cachedGrid 25 34) base25_34 &&
      basicTree 25 34 base25_34) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_34 : Prepared 25 34 := Or.inr ⟨base25_34,init25_34⟩
def base25_35 : Nat := baseWord 25 35
theorem init25_35 : initialOK (boxAt 25 35) (cachedGrid 25 35) base25_35 = true ∧
    basicTree 25 35 base25_35 = true := by
  have h : (initialOK (boxAt 25 35) (cachedGrid 25 35) base25_35 &&
      basicTree 25 35 base25_35) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_35 : Prepared 25 35 := Or.inr ⟨base25_35,init25_35⟩
def base25_36 : Nat := baseWord 25 36
theorem init25_36 : initialOK (boxAt 25 36) (cachedGrid 25 36) base25_36 = true ∧
    basicTree 25 36 base25_36 = true := by
  have h : (initialOK (boxAt 25 36) (cachedGrid 25 36) base25_36 &&
      basicTree 25 36 base25_36) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_36 : Prepared 25 36 := Or.inr ⟨base25_36,init25_36⟩
def base25_37 : Nat := baseWord 25 37
theorem init25_37 : initialOK (boxAt 25 37) (cachedGrid 25 37) base25_37 = true ∧
    basicTree 25 37 base25_37 = true := by
  have h : (initialOK (boxAt 25 37) (cachedGrid 25 37) base25_37 &&
      basicTree 25 37 base25_37) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_37 : Prepared 25 37 := Or.inr ⟨base25_37,init25_37⟩
def base25_38 : Nat := baseWord 25 38
theorem init25_38 : initialOK (boxAt 25 38) (cachedGrid 25 38) base25_38 = true ∧
    basicTree 25 38 base25_38 = true := by
  have h : (initialOK (boxAt 25 38) (cachedGrid 25 38) base25_38 &&
      basicTree 25 38 base25_38) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_38 : Prepared 25 38 := Or.inr ⟨base25_38,init25_38⟩
def base25_39 : Nat := baseWord 25 39
theorem init25_39 : initialOK (boxAt 25 39) (cachedGrid 25 39) base25_39 = true ∧
    basicTree 25 39 base25_39 = true := by
  have h : (initialOK (boxAt 25 39) (cachedGrid 25 39) base25_39 &&
      basicTree 25 39 base25_39) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_39 : Prepared 25 39 := Or.inr ⟨base25_39,init25_39⟩
def base25_40 : Nat := baseWord 25 40
theorem init25_40 : initialOK (boxAt 25 40) (cachedGrid 25 40) base25_40 = true ∧
    basicTree 25 40 base25_40 = true := by
  have h : (initialOK (boxAt 25 40) (cachedGrid 25 40) base25_40 &&
      basicTree 25 40 base25_40) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_40 : Prepared 25 40 := Or.inr ⟨base25_40,init25_40⟩
def base25_41 : Nat := baseWord 25 41
theorem init25_41 : initialOK (boxAt 25 41) (cachedGrid 25 41) base25_41 = true ∧
    basicTree 25 41 base25_41 = true := by
  have h : (initialOK (boxAt 25 41) (cachedGrid 25 41) base25_41 &&
      basicTree 25 41 base25_41) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_41 : Prepared 25 41 := Or.inr ⟨base25_41,init25_41⟩
def base25_42 : Nat := baseWord 25 42
theorem init25_42 : initialOK (boxAt 25 42) (cachedGrid 25 42) base25_42 = true ∧
    basicTree 25 42 base25_42 = true := by
  have h : (initialOK (boxAt 25 42) (cachedGrid 25 42) base25_42 &&
      basicTree 25 42 base25_42) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_42 : Prepared 25 42 := Or.inr ⟨base25_42,init25_42⟩
def base25_43 : Nat := baseWord 25 43
theorem init25_43 : initialOK (boxAt 25 43) (cachedGrid 25 43) base25_43 = true ∧
    basicTree 25 43 base25_43 = true := by
  have h : (initialOK (boxAt 25 43) (cachedGrid 25 43) base25_43 &&
      basicTree 25 43 base25_43) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_43 : Prepared 25 43 := Or.inr ⟨base25_43,init25_43⟩
def base25_44 : Nat := baseWord 25 44
theorem init25_44 : initialOK (boxAt 25 44) (cachedGrid 25 44) base25_44 = true ∧
    basicTree 25 44 base25_44 = true := by
  have h : (initialOK (boxAt 25 44) (cachedGrid 25 44) base25_44 &&
      basicTree 25 44 base25_44) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_44 : Prepared 25 44 := Or.inr ⟨base25_44,init25_44⟩
def base25_45 : Nat := baseWord 25 45
theorem init25_45 : initialOK (boxAt 25 45) (cachedGrid 25 45) base25_45 = true ∧
    basicTree 25 45 base25_45 = true := by
  have h : (initialOK (boxAt 25 45) (cachedGrid 25 45) base25_45 &&
      basicTree 25 45 base25_45) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_45 : Prepared 25 45 := Or.inr ⟨base25_45,init25_45⟩
def base25_46 : Nat := baseWord 25 46
theorem init25_46 : initialOK (boxAt 25 46) (cachedGrid 25 46) base25_46 = true ∧
    basicTree 25 46 base25_46 = true := by
  have h : (initialOK (boxAt 25 46) (cachedGrid 25 46) base25_46 &&
      basicTree 25 46 base25_46) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_46 : Prepared 25 46 := Or.inr ⟨base25_46,init25_46⟩
def base25_47 : Nat := baseWord 25 47
theorem init25_47 : initialOK (boxAt 25 47) (cachedGrid 25 47) base25_47 = true ∧
    basicTree 25 47 base25_47 = true := by
  have h : (initialOK (boxAt 25 47) (cachedGrid 25 47) base25_47 &&
      basicTree 25 47 base25_47) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_47 : Prepared 25 47 := Or.inr ⟨base25_47,init25_47⟩

end Stage8Universal.D512
