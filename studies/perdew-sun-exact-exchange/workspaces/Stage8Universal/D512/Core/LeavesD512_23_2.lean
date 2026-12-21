import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base23_32 : Nat := baseWord 23 32
theorem init23_32 : initialOK (boxAt 23 32) (cachedGrid 23 32) base23_32 = true ∧
    basicTree 23 32 base23_32 = true := by
  have h : (initialOK (boxAt 23 32) (cachedGrid 23 32) base23_32 &&
      basicTree 23 32 base23_32) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_32 : Prepared 23 32 := Or.inr ⟨base23_32,init23_32⟩
def base23_33 : Nat := baseWord 23 33
theorem init23_33 : initialOK (boxAt 23 33) (cachedGrid 23 33) base23_33 = true ∧
    basicTree 23 33 base23_33 = true := by
  have h : (initialOK (boxAt 23 33) (cachedGrid 23 33) base23_33 &&
      basicTree 23 33 base23_33) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_33 : Prepared 23 33 := Or.inr ⟨base23_33,init23_33⟩
def base23_34 : Nat := baseWord 23 34
theorem init23_34 : initialOK (boxAt 23 34) (cachedGrid 23 34) base23_34 = true ∧
    basicTree 23 34 base23_34 = true := by
  have h : (initialOK (boxAt 23 34) (cachedGrid 23 34) base23_34 &&
      basicTree 23 34 base23_34) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_34 : Prepared 23 34 := Or.inr ⟨base23_34,init23_34⟩
def base23_35 : Nat := baseWord 23 35
theorem init23_35 : initialOK (boxAt 23 35) (cachedGrid 23 35) base23_35 = true ∧
    basicTree 23 35 base23_35 = true := by
  have h : (initialOK (boxAt 23 35) (cachedGrid 23 35) base23_35 &&
      basicTree 23 35 base23_35) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_35 : Prepared 23 35 := Or.inr ⟨base23_35,init23_35⟩
def base23_36 : Nat := baseWord 23 36
theorem init23_36 : initialOK (boxAt 23 36) (cachedGrid 23 36) base23_36 = true ∧
    basicTree 23 36 base23_36 = true := by
  have h : (initialOK (boxAt 23 36) (cachedGrid 23 36) base23_36 &&
      basicTree 23 36 base23_36) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_36 : Prepared 23 36 := Or.inr ⟨base23_36,init23_36⟩
def base23_37 : Nat := baseWord 23 37
theorem init23_37 : initialOK (boxAt 23 37) (cachedGrid 23 37) base23_37 = true ∧
    basicTree 23 37 base23_37 = true := by
  have h : (initialOK (boxAt 23 37) (cachedGrid 23 37) base23_37 &&
      basicTree 23 37 base23_37) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_37 : Prepared 23 37 := Or.inr ⟨base23_37,init23_37⟩
def base23_38 : Nat := baseWord 23 38
theorem init23_38 : initialOK (boxAt 23 38) (cachedGrid 23 38) base23_38 = true ∧
    basicTree 23 38 base23_38 = true := by
  have h : (initialOK (boxAt 23 38) (cachedGrid 23 38) base23_38 &&
      basicTree 23 38 base23_38) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_38 : Prepared 23 38 := Or.inr ⟨base23_38,init23_38⟩
def base23_39 : Nat := baseWord 23 39
theorem init23_39 : initialOK (boxAt 23 39) (cachedGrid 23 39) base23_39 = true ∧
    basicTree 23 39 base23_39 = true := by
  have h : (initialOK (boxAt 23 39) (cachedGrid 23 39) base23_39 &&
      basicTree 23 39 base23_39) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_39 : Prepared 23 39 := Or.inr ⟨base23_39,init23_39⟩
def base23_40 : Nat := baseWord 23 40
theorem init23_40 : initialOK (boxAt 23 40) (cachedGrid 23 40) base23_40 = true ∧
    basicTree 23 40 base23_40 = true := by
  have h : (initialOK (boxAt 23 40) (cachedGrid 23 40) base23_40 &&
      basicTree 23 40 base23_40) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_40 : Prepared 23 40 := Or.inr ⟨base23_40,init23_40⟩
def base23_41 : Nat := baseWord 23 41
theorem init23_41 : initialOK (boxAt 23 41) (cachedGrid 23 41) base23_41 = true ∧
    basicTree 23 41 base23_41 = true := by
  have h : (initialOK (boxAt 23 41) (cachedGrid 23 41) base23_41 &&
      basicTree 23 41 base23_41) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_41 : Prepared 23 41 := Or.inr ⟨base23_41,init23_41⟩
def base23_42 : Nat := baseWord 23 42
theorem init23_42 : initialOK (boxAt 23 42) (cachedGrid 23 42) base23_42 = true ∧
    basicTree 23 42 base23_42 = true := by
  have h : (initialOK (boxAt 23 42) (cachedGrid 23 42) base23_42 &&
      basicTree 23 42 base23_42) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_42 : Prepared 23 42 := Or.inr ⟨base23_42,init23_42⟩
def base23_43 : Nat := baseWord 23 43
theorem init23_43 : initialOK (boxAt 23 43) (cachedGrid 23 43) base23_43 = true ∧
    basicTree 23 43 base23_43 = true := by
  have h : (initialOK (boxAt 23 43) (cachedGrid 23 43) base23_43 &&
      basicTree 23 43 base23_43) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_43 : Prepared 23 43 := Or.inr ⟨base23_43,init23_43⟩
def base23_44 : Nat := baseWord 23 44
theorem init23_44 : initialOK (boxAt 23 44) (cachedGrid 23 44) base23_44 = true ∧
    basicTree 23 44 base23_44 = true := by
  have h : (initialOK (boxAt 23 44) (cachedGrid 23 44) base23_44 &&
      basicTree 23 44 base23_44) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_44 : Prepared 23 44 := Or.inr ⟨base23_44,init23_44⟩
def base23_45 : Nat := baseWord 23 45
theorem init23_45 : initialOK (boxAt 23 45) (cachedGrid 23 45) base23_45 = true ∧
    basicTree 23 45 base23_45 = true := by
  have h : (initialOK (boxAt 23 45) (cachedGrid 23 45) base23_45 &&
      basicTree 23 45 base23_45) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_45 : Prepared 23 45 := Or.inr ⟨base23_45,init23_45⟩
def base23_46 : Nat := baseWord 23 46
theorem init23_46 : initialOK (boxAt 23 46) (cachedGrid 23 46) base23_46 = true ∧
    basicTree 23 46 base23_46 = true := by
  have h : (initialOK (boxAt 23 46) (cachedGrid 23 46) base23_46 &&
      basicTree 23 46 base23_46) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_46 : Prepared 23 46 := Or.inr ⟨base23_46,init23_46⟩
def base23_47 : Nat := baseWord 23 47
theorem init23_47 : initialOK (boxAt 23 47) (cachedGrid 23 47) base23_47 = true ∧
    basicTree 23 47 base23_47 = true := by
  have h : (initialOK (boxAt 23 47) (cachedGrid 23 47) base23_47 &&
      basicTree 23 47 base23_47) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_47 : Prepared 23 47 := Or.inr ⟨base23_47,init23_47⟩

end Stage8Universal.D512
