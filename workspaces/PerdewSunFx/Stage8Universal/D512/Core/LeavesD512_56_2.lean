import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base56_32 : Nat := baseWord 56 32
theorem init56_32 : initialOK (boxAt 56 32) (cachedGrid 56 32) base56_32 = true ∧
    basicTree 56 32 base56_32 = true := by
  have h : (initialOK (boxAt 56 32) (cachedGrid 56 32) base56_32 &&
      basicTree 56 32 base56_32) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_32 : Prepared 56 32 := Or.inr ⟨base56_32,init56_32⟩
def base56_33 : Nat := baseWord 56 33
theorem init56_33 : initialOK (boxAt 56 33) (cachedGrid 56 33) base56_33 = true ∧
    basicTree 56 33 base56_33 = true := by
  have h : (initialOK (boxAt 56 33) (cachedGrid 56 33) base56_33 &&
      basicTree 56 33 base56_33) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_33 : Prepared 56 33 := Or.inr ⟨base56_33,init56_33⟩
def base56_34 : Nat := baseWord 56 34
theorem init56_34 : initialOK (boxAt 56 34) (cachedGrid 56 34) base56_34 = true ∧
    basicTree 56 34 base56_34 = true := by
  have h : (initialOK (boxAt 56 34) (cachedGrid 56 34) base56_34 &&
      basicTree 56 34 base56_34) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_34 : Prepared 56 34 := Or.inr ⟨base56_34,init56_34⟩
def base56_35 : Nat := baseWord 56 35
theorem init56_35 : initialOK (boxAt 56 35) (cachedGrid 56 35) base56_35 = true ∧
    basicTree 56 35 base56_35 = true := by
  have h : (initialOK (boxAt 56 35) (cachedGrid 56 35) base56_35 &&
      basicTree 56 35 base56_35) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_35 : Prepared 56 35 := Or.inr ⟨base56_35,init56_35⟩
def base56_36 : Nat := baseWord 56 36
theorem init56_36 : initialOK (boxAt 56 36) (cachedGrid 56 36) base56_36 = true ∧
    basicTree 56 36 base56_36 = true := by
  have h : (initialOK (boxAt 56 36) (cachedGrid 56 36) base56_36 &&
      basicTree 56 36 base56_36) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_36 : Prepared 56 36 := Or.inr ⟨base56_36,init56_36⟩
def base56_37 : Nat := baseWord 56 37
theorem init56_37 : initialOK (boxAt 56 37) (cachedGrid 56 37) base56_37 = true ∧
    basicTree 56 37 base56_37 = true := by
  have h : (initialOK (boxAt 56 37) (cachedGrid 56 37) base56_37 &&
      basicTree 56 37 base56_37) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_37 : Prepared 56 37 := Or.inr ⟨base56_37,init56_37⟩
def base56_38 : Nat := baseWord 56 38
theorem init56_38 : initialOK (boxAt 56 38) (cachedGrid 56 38) base56_38 = true ∧
    basicTree 56 38 base56_38 = true := by
  have h : (initialOK (boxAt 56 38) (cachedGrid 56 38) base56_38 &&
      basicTree 56 38 base56_38) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_38 : Prepared 56 38 := Or.inr ⟨base56_38,init56_38⟩
def base56_39 : Nat := baseWord 56 39
theorem init56_39 : initialOK (boxAt 56 39) (cachedGrid 56 39) base56_39 = true ∧
    basicTree 56 39 base56_39 = true := by
  have h : (initialOK (boxAt 56 39) (cachedGrid 56 39) base56_39 &&
      basicTree 56 39 base56_39) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_39 : Prepared 56 39 := Or.inr ⟨base56_39,init56_39⟩
def base56_40 : Nat := baseWord 56 40
theorem init56_40 : initialOK (boxAt 56 40) (cachedGrid 56 40) base56_40 = true ∧
    basicTree 56 40 base56_40 = true := by
  have h : (initialOK (boxAt 56 40) (cachedGrid 56 40) base56_40 &&
      basicTree 56 40 base56_40) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_40 : Prepared 56 40 := Or.inr ⟨base56_40,init56_40⟩
def base56_41 : Nat := baseWord 56 41
theorem init56_41 : initialOK (boxAt 56 41) (cachedGrid 56 41) base56_41 = true ∧
    basicTree 56 41 base56_41 = true := by
  have h : (initialOK (boxAt 56 41) (cachedGrid 56 41) base56_41 &&
      basicTree 56 41 base56_41) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_41 : Prepared 56 41 := Or.inr ⟨base56_41,init56_41⟩
def base56_42 : Nat := baseWord 56 42
theorem init56_42 : initialOK (boxAt 56 42) (cachedGrid 56 42) base56_42 = true ∧
    basicTree 56 42 base56_42 = true := by
  have h : (initialOK (boxAt 56 42) (cachedGrid 56 42) base56_42 &&
      basicTree 56 42 base56_42) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_42 : Prepared 56 42 := Or.inr ⟨base56_42,init56_42⟩
def base56_43 : Nat := baseWord 56 43
theorem init56_43 : initialOK (boxAt 56 43) (cachedGrid 56 43) base56_43 = true ∧
    basicTree 56 43 base56_43 = true := by
  have h : (initialOK (boxAt 56 43) (cachedGrid 56 43) base56_43 &&
      basicTree 56 43 base56_43) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_43 : Prepared 56 43 := Or.inr ⟨base56_43,init56_43⟩
def base56_44 : Nat := baseWord 56 44
theorem init56_44 : initialOK (boxAt 56 44) (cachedGrid 56 44) base56_44 = true ∧
    basicTree 56 44 base56_44 = true := by
  have h : (initialOK (boxAt 56 44) (cachedGrid 56 44) base56_44 &&
      basicTree 56 44 base56_44) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_44 : Prepared 56 44 := Or.inr ⟨base56_44,init56_44⟩
def base56_45 : Nat := baseWord 56 45
theorem init56_45 : initialOK (boxAt 56 45) (cachedGrid 56 45) base56_45 = true ∧
    basicTree 56 45 base56_45 = true := by
  have h : (initialOK (boxAt 56 45) (cachedGrid 56 45) base56_45 &&
      basicTree 56 45 base56_45) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_45 : Prepared 56 45 := Or.inr ⟨base56_45,init56_45⟩
def base56_46 : Nat := baseWord 56 46
theorem init56_46 : initialOK (boxAt 56 46) (cachedGrid 56 46) base56_46 = true ∧
    basicTree 56 46 base56_46 = true := by
  have h : (initialOK (boxAt 56 46) (cachedGrid 56 46) base56_46 &&
      basicTree 56 46 base56_46) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_46 : Prepared 56 46 := Or.inr ⟨base56_46,init56_46⟩
def base56_47 : Nat := baseWord 56 47
theorem init56_47 : initialOK (boxAt 56 47) (cachedGrid 56 47) base56_47 = true ∧
    basicTree 56 47 base56_47 = true := by
  have h : (initialOK (boxAt 56 47) (cachedGrid 56 47) base56_47 &&
      basicTree 56 47 base56_47) = true := by
    rw [basicTree, treeAt_row 56 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep56_47 : Prepared 56 47 := Or.inr ⟨base56_47,init56_47⟩

end Stage8Universal.D512
