import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base57_32 : Nat := baseWord 57 32
theorem init57_32 : initialOK (boxAt 57 32) (cachedGrid 57 32) base57_32 = true ∧
    basicTree 57 32 base57_32 = true := by
  have h : (initialOK (boxAt 57 32) (cachedGrid 57 32) base57_32 &&
      basicTree 57 32 base57_32) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_32 : Prepared 57 32 := Or.inr ⟨base57_32,init57_32⟩
def base57_33 : Nat := baseWord 57 33
theorem init57_33 : initialOK (boxAt 57 33) (cachedGrid 57 33) base57_33 = true ∧
    basicTree 57 33 base57_33 = true := by
  have h : (initialOK (boxAt 57 33) (cachedGrid 57 33) base57_33 &&
      basicTree 57 33 base57_33) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_33 : Prepared 57 33 := Or.inr ⟨base57_33,init57_33⟩
def base57_34 : Nat := baseWord 57 34
theorem init57_34 : initialOK (boxAt 57 34) (cachedGrid 57 34) base57_34 = true ∧
    basicTree 57 34 base57_34 = true := by
  have h : (initialOK (boxAt 57 34) (cachedGrid 57 34) base57_34 &&
      basicTree 57 34 base57_34) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_34 : Prepared 57 34 := Or.inr ⟨base57_34,init57_34⟩
def base57_35 : Nat := baseWord 57 35
theorem init57_35 : initialOK (boxAt 57 35) (cachedGrid 57 35) base57_35 = true ∧
    basicTree 57 35 base57_35 = true := by
  have h : (initialOK (boxAt 57 35) (cachedGrid 57 35) base57_35 &&
      basicTree 57 35 base57_35) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_35 : Prepared 57 35 := Or.inr ⟨base57_35,init57_35⟩
def base57_36 : Nat := baseWord 57 36
theorem init57_36 : initialOK (boxAt 57 36) (cachedGrid 57 36) base57_36 = true ∧
    basicTree 57 36 base57_36 = true := by
  have h : (initialOK (boxAt 57 36) (cachedGrid 57 36) base57_36 &&
      basicTree 57 36 base57_36) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_36 : Prepared 57 36 := Or.inr ⟨base57_36,init57_36⟩
def base57_37 : Nat := baseWord 57 37
theorem init57_37 : initialOK (boxAt 57 37) (cachedGrid 57 37) base57_37 = true ∧
    basicTree 57 37 base57_37 = true := by
  have h : (initialOK (boxAt 57 37) (cachedGrid 57 37) base57_37 &&
      basicTree 57 37 base57_37) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_37 : Prepared 57 37 := Or.inr ⟨base57_37,init57_37⟩
def base57_38 : Nat := baseWord 57 38
theorem init57_38 : initialOK (boxAt 57 38) (cachedGrid 57 38) base57_38 = true ∧
    basicTree 57 38 base57_38 = true := by
  have h : (initialOK (boxAt 57 38) (cachedGrid 57 38) base57_38 &&
      basicTree 57 38 base57_38) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_38 : Prepared 57 38 := Or.inr ⟨base57_38,init57_38⟩
def base57_39 : Nat := baseWord 57 39
theorem init57_39 : initialOK (boxAt 57 39) (cachedGrid 57 39) base57_39 = true ∧
    basicTree 57 39 base57_39 = true := by
  have h : (initialOK (boxAt 57 39) (cachedGrid 57 39) base57_39 &&
      basicTree 57 39 base57_39) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_39 : Prepared 57 39 := Or.inr ⟨base57_39,init57_39⟩
def base57_40 : Nat := baseWord 57 40
theorem init57_40 : initialOK (boxAt 57 40) (cachedGrid 57 40) base57_40 = true ∧
    basicTree 57 40 base57_40 = true := by
  have h : (initialOK (boxAt 57 40) (cachedGrid 57 40) base57_40 &&
      basicTree 57 40 base57_40) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_40 : Prepared 57 40 := Or.inr ⟨base57_40,init57_40⟩
def base57_41 : Nat := baseWord 57 41
theorem init57_41 : initialOK (boxAt 57 41) (cachedGrid 57 41) base57_41 = true ∧
    basicTree 57 41 base57_41 = true := by
  have h : (initialOK (boxAt 57 41) (cachedGrid 57 41) base57_41 &&
      basicTree 57 41 base57_41) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_41 : Prepared 57 41 := Or.inr ⟨base57_41,init57_41⟩
def base57_42 : Nat := baseWord 57 42
theorem init57_42 : initialOK (boxAt 57 42) (cachedGrid 57 42) base57_42 = true ∧
    basicTree 57 42 base57_42 = true := by
  have h : (initialOK (boxAt 57 42) (cachedGrid 57 42) base57_42 &&
      basicTree 57 42 base57_42) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_42 : Prepared 57 42 := Or.inr ⟨base57_42,init57_42⟩
def base57_43 : Nat := baseWord 57 43
theorem init57_43 : initialOK (boxAt 57 43) (cachedGrid 57 43) base57_43 = true ∧
    basicTree 57 43 base57_43 = true := by
  have h : (initialOK (boxAt 57 43) (cachedGrid 57 43) base57_43 &&
      basicTree 57 43 base57_43) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_43 : Prepared 57 43 := Or.inr ⟨base57_43,init57_43⟩
def base57_44 : Nat := baseWord 57 44
theorem init57_44 : initialOK (boxAt 57 44) (cachedGrid 57 44) base57_44 = true ∧
    basicTree 57 44 base57_44 = true := by
  have h : (initialOK (boxAt 57 44) (cachedGrid 57 44) base57_44 &&
      basicTree 57 44 base57_44) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_44 : Prepared 57 44 := Or.inr ⟨base57_44,init57_44⟩
def base57_45 : Nat := baseWord 57 45
theorem init57_45 : initialOK (boxAt 57 45) (cachedGrid 57 45) base57_45 = true ∧
    basicTree 57 45 base57_45 = true := by
  have h : (initialOK (boxAt 57 45) (cachedGrid 57 45) base57_45 &&
      basicTree 57 45 base57_45) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_45 : Prepared 57 45 := Or.inr ⟨base57_45,init57_45⟩
def base57_46 : Nat := baseWord 57 46
theorem init57_46 : initialOK (boxAt 57 46) (cachedGrid 57 46) base57_46 = true ∧
    basicTree 57 46 base57_46 = true := by
  have h : (initialOK (boxAt 57 46) (cachedGrid 57 46) base57_46 &&
      basicTree 57 46 base57_46) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_46 : Prepared 57 46 := Or.inr ⟨base57_46,init57_46⟩
def base57_47 : Nat := baseWord 57 47
theorem init57_47 : initialOK (boxAt 57 47) (cachedGrid 57 47) base57_47 = true ∧
    basicTree 57 47 base57_47 = true := by
  have h : (initialOK (boxAt 57 47) (cachedGrid 57 47) base57_47 &&
      basicTree 57 47 base57_47) = true := by
    rw [basicTree, treeAt_row 57 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep57_47 : Prepared 57 47 := Or.inr ⟨base57_47,init57_47⟩

end Stage8Universal.D512
