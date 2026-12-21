import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_32 : Nat := baseWord 9 32
theorem init9_32 : initialOK (boxAt 9 32) (cachedGrid 9 32) base9_32 = true ∧
    basicTree 9 32 base9_32 = true := by
  have h : (initialOK (boxAt 9 32) (cachedGrid 9 32) base9_32 &&
      basicTree 9 32 base9_32) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_32 : Prepared 9 32 := Or.inr ⟨base9_32,init9_32⟩
def base9_33 : Nat := baseWord 9 33
theorem init9_33 : initialOK (boxAt 9 33) (cachedGrid 9 33) base9_33 = true ∧
    basicTree 9 33 base9_33 = true := by
  have h : (initialOK (boxAt 9 33) (cachedGrid 9 33) base9_33 &&
      basicTree 9 33 base9_33) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_33 : Prepared 9 33 := Or.inr ⟨base9_33,init9_33⟩
def base9_34 : Nat := baseWord 9 34
theorem init9_34 : initialOK (boxAt 9 34) (cachedGrid 9 34) base9_34 = true ∧
    basicTree 9 34 base9_34 = true := by
  have h : (initialOK (boxAt 9 34) (cachedGrid 9 34) base9_34 &&
      basicTree 9 34 base9_34) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_34 : Prepared 9 34 := Or.inr ⟨base9_34,init9_34⟩
def base9_35 : Nat := baseWord 9 35
theorem init9_35 : initialOK (boxAt 9 35) (cachedGrid 9 35) base9_35 = true ∧
    basicTree 9 35 base9_35 = true := by
  have h : (initialOK (boxAt 9 35) (cachedGrid 9 35) base9_35 &&
      basicTree 9 35 base9_35) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_35 : Prepared 9 35 := Or.inr ⟨base9_35,init9_35⟩
def base9_36 : Nat := baseWord 9 36
theorem init9_36 : initialOK (boxAt 9 36) (cachedGrid 9 36) base9_36 = true ∧
    basicTree 9 36 base9_36 = true := by
  have h : (initialOK (boxAt 9 36) (cachedGrid 9 36) base9_36 &&
      basicTree 9 36 base9_36) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_36 : Prepared 9 36 := Or.inr ⟨base9_36,init9_36⟩
def base9_37 : Nat := baseWord 9 37
theorem init9_37 : initialOK (boxAt 9 37) (cachedGrid 9 37) base9_37 = true ∧
    basicTree 9 37 base9_37 = true := by
  have h : (initialOK (boxAt 9 37) (cachedGrid 9 37) base9_37 &&
      basicTree 9 37 base9_37) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_37 : Prepared 9 37 := Or.inr ⟨base9_37,init9_37⟩
def base9_38 : Nat := baseWord 9 38
theorem init9_38 : initialOK (boxAt 9 38) (cachedGrid 9 38) base9_38 = true ∧
    basicTree 9 38 base9_38 = true := by
  have h : (initialOK (boxAt 9 38) (cachedGrid 9 38) base9_38 &&
      basicTree 9 38 base9_38) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_38 : Prepared 9 38 := Or.inr ⟨base9_38,init9_38⟩
def base9_39 : Nat := baseWord 9 39
theorem init9_39 : initialOK (boxAt 9 39) (cachedGrid 9 39) base9_39 = true ∧
    basicTree 9 39 base9_39 = true := by
  have h : (initialOK (boxAt 9 39) (cachedGrid 9 39) base9_39 &&
      basicTree 9 39 base9_39) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_39 : Prepared 9 39 := Or.inr ⟨base9_39,init9_39⟩
def base9_40 : Nat := baseWord 9 40
theorem init9_40 : initialOK (boxAt 9 40) (cachedGrid 9 40) base9_40 = true ∧
    basicTree 9 40 base9_40 = true := by
  have h : (initialOK (boxAt 9 40) (cachedGrid 9 40) base9_40 &&
      basicTree 9 40 base9_40) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_40 : Prepared 9 40 := Or.inr ⟨base9_40,init9_40⟩
def base9_41 : Nat := baseWord 9 41
theorem init9_41 : initialOK (boxAt 9 41) (cachedGrid 9 41) base9_41 = true ∧
    basicTree 9 41 base9_41 = true := by
  have h : (initialOK (boxAt 9 41) (cachedGrid 9 41) base9_41 &&
      basicTree 9 41 base9_41) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_41 : Prepared 9 41 := Or.inr ⟨base9_41,init9_41⟩
def base9_42 : Nat := baseWord 9 42
theorem init9_42 : initialOK (boxAt 9 42) (cachedGrid 9 42) base9_42 = true ∧
    basicTree 9 42 base9_42 = true := by
  have h : (initialOK (boxAt 9 42) (cachedGrid 9 42) base9_42 &&
      basicTree 9 42 base9_42) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_42 : Prepared 9 42 := Or.inr ⟨base9_42,init9_42⟩
def base9_43 : Nat := baseWord 9 43
theorem init9_43 : initialOK (boxAt 9 43) (cachedGrid 9 43) base9_43 = true ∧
    basicTree 9 43 base9_43 = true := by
  have h : (initialOK (boxAt 9 43) (cachedGrid 9 43) base9_43 &&
      basicTree 9 43 base9_43) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_43 : Prepared 9 43 := Or.inr ⟨base9_43,init9_43⟩
def base9_44 : Nat := baseWord 9 44
theorem init9_44 : initialOK (boxAt 9 44) (cachedGrid 9 44) base9_44 = true ∧
    basicTree 9 44 base9_44 = true := by
  have h : (initialOK (boxAt 9 44) (cachedGrid 9 44) base9_44 &&
      basicTree 9 44 base9_44) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_44 : Prepared 9 44 := Or.inr ⟨base9_44,init9_44⟩
def base9_45 : Nat := baseWord 9 45
theorem init9_45 : initialOK (boxAt 9 45) (cachedGrid 9 45) base9_45 = true ∧
    basicTree 9 45 base9_45 = true := by
  have h : (initialOK (boxAt 9 45) (cachedGrid 9 45) base9_45 &&
      basicTree 9 45 base9_45) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_45 : Prepared 9 45 := Or.inr ⟨base9_45,init9_45⟩
def base9_46 : Nat := baseWord 9 46
theorem init9_46 : initialOK (boxAt 9 46) (cachedGrid 9 46) base9_46 = true ∧
    basicTree 9 46 base9_46 = true := by
  have h : (initialOK (boxAt 9 46) (cachedGrid 9 46) base9_46 &&
      basicTree 9 46 base9_46) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_46 : Prepared 9 46 := Or.inr ⟨base9_46,init9_46⟩
def base9_47 : Nat := baseWord 9 47
theorem init9_47 : initialOK (boxAt 9 47) (cachedGrid 9 47) base9_47 = true ∧
    basicTree 9 47 base9_47 = true := by
  have h : (initialOK (boxAt 9 47) (cachedGrid 9 47) base9_47 &&
      basicTree 9 47 base9_47) = true := by
    rw [basicTree, treeAt_row 9 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep9_47 : Prepared 9 47 := Or.inr ⟨base9_47,init9_47⟩

end Stage8Universal.D512
