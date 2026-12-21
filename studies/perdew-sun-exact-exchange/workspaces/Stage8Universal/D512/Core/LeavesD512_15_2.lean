import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base15_32 : Nat := baseWord 15 32
theorem init15_32 : initialOK (boxAt 15 32) (cachedGrid 15 32) base15_32 = true ∧
    basicTree 15 32 base15_32 = true := by
  have h : (initialOK (boxAt 15 32) (cachedGrid 15 32) base15_32 &&
      basicTree 15 32 base15_32) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_32 : Prepared 15 32 := Or.inr ⟨base15_32,init15_32⟩
def base15_33 : Nat := baseWord 15 33
theorem init15_33 : initialOK (boxAt 15 33) (cachedGrid 15 33) base15_33 = true ∧
    basicTree 15 33 base15_33 = true := by
  have h : (initialOK (boxAt 15 33) (cachedGrid 15 33) base15_33 &&
      basicTree 15 33 base15_33) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_33 : Prepared 15 33 := Or.inr ⟨base15_33,init15_33⟩
def base15_34 : Nat := baseWord 15 34
theorem init15_34 : initialOK (boxAt 15 34) (cachedGrid 15 34) base15_34 = true ∧
    basicTree 15 34 base15_34 = true := by
  have h : (initialOK (boxAt 15 34) (cachedGrid 15 34) base15_34 &&
      basicTree 15 34 base15_34) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_34 : Prepared 15 34 := Or.inr ⟨base15_34,init15_34⟩
def base15_35 : Nat := baseWord 15 35
theorem init15_35 : initialOK (boxAt 15 35) (cachedGrid 15 35) base15_35 = true ∧
    basicTree 15 35 base15_35 = true := by
  have h : (initialOK (boxAt 15 35) (cachedGrid 15 35) base15_35 &&
      basicTree 15 35 base15_35) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_35 : Prepared 15 35 := Or.inr ⟨base15_35,init15_35⟩
def base15_36 : Nat := baseWord 15 36
theorem init15_36 : initialOK (boxAt 15 36) (cachedGrid 15 36) base15_36 = true ∧
    basicTree 15 36 base15_36 = true := by
  have h : (initialOK (boxAt 15 36) (cachedGrid 15 36) base15_36 &&
      basicTree 15 36 base15_36) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_36 : Prepared 15 36 := Or.inr ⟨base15_36,init15_36⟩
def base15_37 : Nat := baseWord 15 37
theorem init15_37 : initialOK (boxAt 15 37) (cachedGrid 15 37) base15_37 = true ∧
    basicTree 15 37 base15_37 = true := by
  have h : (initialOK (boxAt 15 37) (cachedGrid 15 37) base15_37 &&
      basicTree 15 37 base15_37) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_37 : Prepared 15 37 := Or.inr ⟨base15_37,init15_37⟩
def base15_38 : Nat := baseWord 15 38
theorem init15_38 : initialOK (boxAt 15 38) (cachedGrid 15 38) base15_38 = true ∧
    basicTree 15 38 base15_38 = true := by
  have h : (initialOK (boxAt 15 38) (cachedGrid 15 38) base15_38 &&
      basicTree 15 38 base15_38) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_38 : Prepared 15 38 := Or.inr ⟨base15_38,init15_38⟩
def base15_39 : Nat := baseWord 15 39
theorem init15_39 : initialOK (boxAt 15 39) (cachedGrid 15 39) base15_39 = true ∧
    basicTree 15 39 base15_39 = true := by
  have h : (initialOK (boxAt 15 39) (cachedGrid 15 39) base15_39 &&
      basicTree 15 39 base15_39) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_39 : Prepared 15 39 := Or.inr ⟨base15_39,init15_39⟩
def base15_40 : Nat := baseWord 15 40
theorem init15_40 : initialOK (boxAt 15 40) (cachedGrid 15 40) base15_40 = true ∧
    basicTree 15 40 base15_40 = true := by
  have h : (initialOK (boxAt 15 40) (cachedGrid 15 40) base15_40 &&
      basicTree 15 40 base15_40) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_40 : Prepared 15 40 := Or.inr ⟨base15_40,init15_40⟩
def base15_41 : Nat := baseWord 15 41
theorem init15_41 : initialOK (boxAt 15 41) (cachedGrid 15 41) base15_41 = true ∧
    basicTree 15 41 base15_41 = true := by
  have h : (initialOK (boxAt 15 41) (cachedGrid 15 41) base15_41 &&
      basicTree 15 41 base15_41) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_41 : Prepared 15 41 := Or.inr ⟨base15_41,init15_41⟩
def base15_42 : Nat := baseWord 15 42
theorem init15_42 : initialOK (boxAt 15 42) (cachedGrid 15 42) base15_42 = true ∧
    basicTree 15 42 base15_42 = true := by
  have h : (initialOK (boxAt 15 42) (cachedGrid 15 42) base15_42 &&
      basicTree 15 42 base15_42) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_42 : Prepared 15 42 := Or.inr ⟨base15_42,init15_42⟩
def base15_43 : Nat := baseWord 15 43
theorem init15_43 : initialOK (boxAt 15 43) (cachedGrid 15 43) base15_43 = true ∧
    basicTree 15 43 base15_43 = true := by
  have h : (initialOK (boxAt 15 43) (cachedGrid 15 43) base15_43 &&
      basicTree 15 43 base15_43) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_43 : Prepared 15 43 := Or.inr ⟨base15_43,init15_43⟩
def base15_44 : Nat := baseWord 15 44
theorem init15_44 : initialOK (boxAt 15 44) (cachedGrid 15 44) base15_44 = true ∧
    basicTree 15 44 base15_44 = true := by
  have h : (initialOK (boxAt 15 44) (cachedGrid 15 44) base15_44 &&
      basicTree 15 44 base15_44) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_44 : Prepared 15 44 := Or.inr ⟨base15_44,init15_44⟩
def base15_45 : Nat := baseWord 15 45
theorem init15_45 : initialOK (boxAt 15 45) (cachedGrid 15 45) base15_45 = true ∧
    basicTree 15 45 base15_45 = true := by
  have h : (initialOK (boxAt 15 45) (cachedGrid 15 45) base15_45 &&
      basicTree 15 45 base15_45) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_45 : Prepared 15 45 := Or.inr ⟨base15_45,init15_45⟩
def base15_46 : Nat := baseWord 15 46
theorem init15_46 : initialOK (boxAt 15 46) (cachedGrid 15 46) base15_46 = true ∧
    basicTree 15 46 base15_46 = true := by
  have h : (initialOK (boxAt 15 46) (cachedGrid 15 46) base15_46 &&
      basicTree 15 46 base15_46) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_46 : Prepared 15 46 := Or.inr ⟨base15_46,init15_46⟩
def base15_47 : Nat := baseWord 15 47
theorem init15_47 : initialOK (boxAt 15 47) (cachedGrid 15 47) base15_47 = true ∧
    basicTree 15 47 base15_47 = true := by
  have h : (initialOK (boxAt 15 47) (cachedGrid 15 47) base15_47 &&
      basicTree 15 47 base15_47) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_47 : Prepared 15 47 := Or.inr ⟨base15_47,init15_47⟩

end Stage8Universal.D512
