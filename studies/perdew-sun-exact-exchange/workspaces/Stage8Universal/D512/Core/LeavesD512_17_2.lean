import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_32 : Nat := baseWord 17 32
theorem init17_32 : initialOK (boxAt 17 32) (cachedGrid 17 32) base17_32 = true ∧
    basicTree 17 32 base17_32 = true := by
  have h : (initialOK (boxAt 17 32) (cachedGrid 17 32) base17_32 &&
      basicTree 17 32 base17_32) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_32 : Prepared 17 32 := Or.inr ⟨base17_32,init17_32⟩
def base17_33 : Nat := baseWord 17 33
theorem init17_33 : initialOK (boxAt 17 33) (cachedGrid 17 33) base17_33 = true ∧
    basicTree 17 33 base17_33 = true := by
  have h : (initialOK (boxAt 17 33) (cachedGrid 17 33) base17_33 &&
      basicTree 17 33 base17_33) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_33 : Prepared 17 33 := Or.inr ⟨base17_33,init17_33⟩
def base17_34 : Nat := baseWord 17 34
theorem init17_34 : initialOK (boxAt 17 34) (cachedGrid 17 34) base17_34 = true ∧
    basicTree 17 34 base17_34 = true := by
  have h : (initialOK (boxAt 17 34) (cachedGrid 17 34) base17_34 &&
      basicTree 17 34 base17_34) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_34 : Prepared 17 34 := Or.inr ⟨base17_34,init17_34⟩
def base17_35 : Nat := baseWord 17 35
theorem init17_35 : initialOK (boxAt 17 35) (cachedGrid 17 35) base17_35 = true ∧
    basicTree 17 35 base17_35 = true := by
  have h : (initialOK (boxAt 17 35) (cachedGrid 17 35) base17_35 &&
      basicTree 17 35 base17_35) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_35 : Prepared 17 35 := Or.inr ⟨base17_35,init17_35⟩
def base17_36 : Nat := baseWord 17 36
theorem init17_36 : initialOK (boxAt 17 36) (cachedGrid 17 36) base17_36 = true ∧
    basicTree 17 36 base17_36 = true := by
  have h : (initialOK (boxAt 17 36) (cachedGrid 17 36) base17_36 &&
      basicTree 17 36 base17_36) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_36 : Prepared 17 36 := Or.inr ⟨base17_36,init17_36⟩
def base17_37 : Nat := baseWord 17 37
theorem init17_37 : initialOK (boxAt 17 37) (cachedGrid 17 37) base17_37 = true ∧
    basicTree 17 37 base17_37 = true := by
  have h : (initialOK (boxAt 17 37) (cachedGrid 17 37) base17_37 &&
      basicTree 17 37 base17_37) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_37 : Prepared 17 37 := Or.inr ⟨base17_37,init17_37⟩
def base17_38 : Nat := baseWord 17 38
theorem init17_38 : initialOK (boxAt 17 38) (cachedGrid 17 38) base17_38 = true ∧
    basicTree 17 38 base17_38 = true := by
  have h : (initialOK (boxAt 17 38) (cachedGrid 17 38) base17_38 &&
      basicTree 17 38 base17_38) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_38 : Prepared 17 38 := Or.inr ⟨base17_38,init17_38⟩
def base17_39 : Nat := baseWord 17 39
theorem init17_39 : initialOK (boxAt 17 39) (cachedGrid 17 39) base17_39 = true ∧
    basicTree 17 39 base17_39 = true := by
  have h : (initialOK (boxAt 17 39) (cachedGrid 17 39) base17_39 &&
      basicTree 17 39 base17_39) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_39 : Prepared 17 39 := Or.inr ⟨base17_39,init17_39⟩
def base17_40 : Nat := baseWord 17 40
theorem init17_40 : initialOK (boxAt 17 40) (cachedGrid 17 40) base17_40 = true ∧
    basicTree 17 40 base17_40 = true := by
  have h : (initialOK (boxAt 17 40) (cachedGrid 17 40) base17_40 &&
      basicTree 17 40 base17_40) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_40 : Prepared 17 40 := Or.inr ⟨base17_40,init17_40⟩
def base17_41 : Nat := baseWord 17 41
theorem init17_41 : initialOK (boxAt 17 41) (cachedGrid 17 41) base17_41 = true ∧
    basicTree 17 41 base17_41 = true := by
  have h : (initialOK (boxAt 17 41) (cachedGrid 17 41) base17_41 &&
      basicTree 17 41 base17_41) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_41 : Prepared 17 41 := Or.inr ⟨base17_41,init17_41⟩
def base17_42 : Nat := baseWord 17 42
theorem init17_42 : initialOK (boxAt 17 42) (cachedGrid 17 42) base17_42 = true ∧
    basicTree 17 42 base17_42 = true := by
  have h : (initialOK (boxAt 17 42) (cachedGrid 17 42) base17_42 &&
      basicTree 17 42 base17_42) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_42 : Prepared 17 42 := Or.inr ⟨base17_42,init17_42⟩
def base17_43 : Nat := baseWord 17 43
theorem init17_43 : initialOK (boxAt 17 43) (cachedGrid 17 43) base17_43 = true ∧
    basicTree 17 43 base17_43 = true := by
  have h : (initialOK (boxAt 17 43) (cachedGrid 17 43) base17_43 &&
      basicTree 17 43 base17_43) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_43 : Prepared 17 43 := Or.inr ⟨base17_43,init17_43⟩
def base17_44 : Nat := baseWord 17 44
theorem init17_44 : initialOK (boxAt 17 44) (cachedGrid 17 44) base17_44 = true ∧
    basicTree 17 44 base17_44 = true := by
  have h : (initialOK (boxAt 17 44) (cachedGrid 17 44) base17_44 &&
      basicTree 17 44 base17_44) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_44 : Prepared 17 44 := Or.inr ⟨base17_44,init17_44⟩
def base17_45 : Nat := baseWord 17 45
theorem init17_45 : initialOK (boxAt 17 45) (cachedGrid 17 45) base17_45 = true ∧
    basicTree 17 45 base17_45 = true := by
  have h : (initialOK (boxAt 17 45) (cachedGrid 17 45) base17_45 &&
      basicTree 17 45 base17_45) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_45 : Prepared 17 45 := Or.inr ⟨base17_45,init17_45⟩
def base17_46 : Nat := baseWord 17 46
theorem init17_46 : initialOK (boxAt 17 46) (cachedGrid 17 46) base17_46 = true ∧
    basicTree 17 46 base17_46 = true := by
  have h : (initialOK (boxAt 17 46) (cachedGrid 17 46) base17_46 &&
      basicTree 17 46 base17_46) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_46 : Prepared 17 46 := Or.inr ⟨base17_46,init17_46⟩
def base17_47 : Nat := baseWord 17 47
theorem init17_47 : initialOK (boxAt 17 47) (cachedGrid 17 47) base17_47 = true ∧
    basicTree 17 47 base17_47 = true := by
  have h : (initialOK (boxAt 17 47) (cachedGrid 17 47) base17_47 &&
      basicTree 17 47 base17_47) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_47 : Prepared 17 47 := Or.inr ⟨base17_47,init17_47⟩

end Stage8Universal.D512
