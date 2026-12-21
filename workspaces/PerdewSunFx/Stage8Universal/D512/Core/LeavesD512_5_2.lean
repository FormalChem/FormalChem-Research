import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_32 : Nat := baseWord 5 32
theorem init5_32 : initialOK (boxAt 5 32) (cachedGrid 5 32) base5_32 = true ∧
    basicTree 5 32 base5_32 = true := by
  have h : (initialOK (boxAt 5 32) (cachedGrid 5 32) base5_32 &&
      basicTree 5 32 base5_32) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_32 : Prepared 5 32 := Or.inr ⟨base5_32,init5_32⟩
def base5_33 : Nat := baseWord 5 33
theorem init5_33 : initialOK (boxAt 5 33) (cachedGrid 5 33) base5_33 = true ∧
    basicTree 5 33 base5_33 = true := by
  have h : (initialOK (boxAt 5 33) (cachedGrid 5 33) base5_33 &&
      basicTree 5 33 base5_33) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_33 : Prepared 5 33 := Or.inr ⟨base5_33,init5_33⟩
def base5_34 : Nat := baseWord 5 34
theorem init5_34 : initialOK (boxAt 5 34) (cachedGrid 5 34) base5_34 = true ∧
    basicTree 5 34 base5_34 = true := by
  have h : (initialOK (boxAt 5 34) (cachedGrid 5 34) base5_34 &&
      basicTree 5 34 base5_34) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_34 : Prepared 5 34 := Or.inr ⟨base5_34,init5_34⟩
def base5_35 : Nat := baseWord 5 35
theorem init5_35 : initialOK (boxAt 5 35) (cachedGrid 5 35) base5_35 = true ∧
    basicTree 5 35 base5_35 = true := by
  have h : (initialOK (boxAt 5 35) (cachedGrid 5 35) base5_35 &&
      basicTree 5 35 base5_35) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_35 : Prepared 5 35 := Or.inr ⟨base5_35,init5_35⟩
def base5_36 : Nat := baseWord 5 36
theorem init5_36 : initialOK (boxAt 5 36) (cachedGrid 5 36) base5_36 = true ∧
    basicTree 5 36 base5_36 = true := by
  have h : (initialOK (boxAt 5 36) (cachedGrid 5 36) base5_36 &&
      basicTree 5 36 base5_36) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_36 : Prepared 5 36 := Or.inr ⟨base5_36,init5_36⟩
def base5_37 : Nat := baseWord 5 37
theorem init5_37 : initialOK (boxAt 5 37) (cachedGrid 5 37) base5_37 = true ∧
    basicTree 5 37 base5_37 = true := by
  have h : (initialOK (boxAt 5 37) (cachedGrid 5 37) base5_37 &&
      basicTree 5 37 base5_37) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_37 : Prepared 5 37 := Or.inr ⟨base5_37,init5_37⟩
def base5_38 : Nat := baseWord 5 38
theorem init5_38 : initialOK (boxAt 5 38) (cachedGrid 5 38) base5_38 = true ∧
    basicTree 5 38 base5_38 = true := by
  have h : (initialOK (boxAt 5 38) (cachedGrid 5 38) base5_38 &&
      basicTree 5 38 base5_38) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_38 : Prepared 5 38 := Or.inr ⟨base5_38,init5_38⟩
def base5_39 : Nat := baseWord 5 39
theorem init5_39 : initialOK (boxAt 5 39) (cachedGrid 5 39) base5_39 = true ∧
    basicTree 5 39 base5_39 = true := by
  have h : (initialOK (boxAt 5 39) (cachedGrid 5 39) base5_39 &&
      basicTree 5 39 base5_39) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_39 : Prepared 5 39 := Or.inr ⟨base5_39,init5_39⟩
def base5_40 : Nat := baseWord 5 40
theorem init5_40 : initialOK (boxAt 5 40) (cachedGrid 5 40) base5_40 = true ∧
    basicTree 5 40 base5_40 = true := by
  have h : (initialOK (boxAt 5 40) (cachedGrid 5 40) base5_40 &&
      basicTree 5 40 base5_40) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_40 : Prepared 5 40 := Or.inr ⟨base5_40,init5_40⟩
def base5_41 : Nat := baseWord 5 41
theorem init5_41 : initialOK (boxAt 5 41) (cachedGrid 5 41) base5_41 = true ∧
    basicTree 5 41 base5_41 = true := by
  have h : (initialOK (boxAt 5 41) (cachedGrid 5 41) base5_41 &&
      basicTree 5 41 base5_41) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_41 : Prepared 5 41 := Or.inr ⟨base5_41,init5_41⟩
def base5_42 : Nat := baseWord 5 42
theorem init5_42 : initialOK (boxAt 5 42) (cachedGrid 5 42) base5_42 = true ∧
    basicTree 5 42 base5_42 = true := by
  have h : (initialOK (boxAt 5 42) (cachedGrid 5 42) base5_42 &&
      basicTree 5 42 base5_42) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_42 : Prepared 5 42 := Or.inr ⟨base5_42,init5_42⟩
def base5_43 : Nat := baseWord 5 43
theorem init5_43 : initialOK (boxAt 5 43) (cachedGrid 5 43) base5_43 = true ∧
    basicTree 5 43 base5_43 = true := by
  have h : (initialOK (boxAt 5 43) (cachedGrid 5 43) base5_43 &&
      basicTree 5 43 base5_43) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_43 : Prepared 5 43 := Or.inr ⟨base5_43,init5_43⟩
def base5_44 : Nat := baseWord 5 44
theorem init5_44 : initialOK (boxAt 5 44) (cachedGrid 5 44) base5_44 = true ∧
    basicTree 5 44 base5_44 = true := by
  have h : (initialOK (boxAt 5 44) (cachedGrid 5 44) base5_44 &&
      basicTree 5 44 base5_44) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_44 : Prepared 5 44 := Or.inr ⟨base5_44,init5_44⟩
def base5_45 : Nat := baseWord 5 45
theorem init5_45 : initialOK (boxAt 5 45) (cachedGrid 5 45) base5_45 = true ∧
    basicTree 5 45 base5_45 = true := by
  have h : (initialOK (boxAt 5 45) (cachedGrid 5 45) base5_45 &&
      basicTree 5 45 base5_45) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_45 : Prepared 5 45 := Or.inr ⟨base5_45,init5_45⟩
def base5_46 : Nat := baseWord 5 46
theorem init5_46 : initialOK (boxAt 5 46) (cachedGrid 5 46) base5_46 = true ∧
    basicTree 5 46 base5_46 = true := by
  have h : (initialOK (boxAt 5 46) (cachedGrid 5 46) base5_46 &&
      basicTree 5 46 base5_46) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_46 : Prepared 5 46 := Or.inr ⟨base5_46,init5_46⟩
def base5_47 : Nat := baseWord 5 47
theorem init5_47 : initialOK (boxAt 5 47) (cachedGrid 5 47) base5_47 = true ∧
    basicTree 5 47 base5_47 = true := by
  have h : (initialOK (boxAt 5 47) (cachedGrid 5 47) base5_47 &&
      basicTree 5 47 base5_47) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_47 : Prepared 5 47 := Or.inr ⟨base5_47,init5_47⟩

end Stage8Universal.D512
