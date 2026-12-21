import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base66_32 : Nat := baseWord 66 32
theorem init66_32 : initialOK (boxAt 66 32) (cachedGrid 66 32) base66_32 = true ∧
    basicTree 66 32 base66_32 = true := by
  have h : (initialOK (boxAt 66 32) (cachedGrid 66 32) base66_32 &&
      basicTree 66 32 base66_32) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_32 : Prepared 66 32 := Or.inr ⟨base66_32,init66_32⟩
def base66_33 : Nat := baseWord 66 33
theorem init66_33 : initialOK (boxAt 66 33) (cachedGrid 66 33) base66_33 = true ∧
    basicTree 66 33 base66_33 = true := by
  have h : (initialOK (boxAt 66 33) (cachedGrid 66 33) base66_33 &&
      basicTree 66 33 base66_33) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_33 : Prepared 66 33 := Or.inr ⟨base66_33,init66_33⟩
def base66_34 : Nat := baseWord 66 34
theorem init66_34 : initialOK (boxAt 66 34) (cachedGrid 66 34) base66_34 = true ∧
    basicTree 66 34 base66_34 = true := by
  have h : (initialOK (boxAt 66 34) (cachedGrid 66 34) base66_34 &&
      basicTree 66 34 base66_34) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_34 : Prepared 66 34 := Or.inr ⟨base66_34,init66_34⟩
def base66_35 : Nat := baseWord 66 35
theorem init66_35 : initialOK (boxAt 66 35) (cachedGrid 66 35) base66_35 = true ∧
    basicTree 66 35 base66_35 = true := by
  have h : (initialOK (boxAt 66 35) (cachedGrid 66 35) base66_35 &&
      basicTree 66 35 base66_35) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_35 : Prepared 66 35 := Or.inr ⟨base66_35,init66_35⟩
def base66_36 : Nat := baseWord 66 36
theorem init66_36 : initialOK (boxAt 66 36) (cachedGrid 66 36) base66_36 = true ∧
    basicTree 66 36 base66_36 = true := by
  have h : (initialOK (boxAt 66 36) (cachedGrid 66 36) base66_36 &&
      basicTree 66 36 base66_36) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_36 : Prepared 66 36 := Or.inr ⟨base66_36,init66_36⟩
def base66_37 : Nat := baseWord 66 37
theorem init66_37 : initialOK (boxAt 66 37) (cachedGrid 66 37) base66_37 = true ∧
    basicTree 66 37 base66_37 = true := by
  have h : (initialOK (boxAt 66 37) (cachedGrid 66 37) base66_37 &&
      basicTree 66 37 base66_37) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_37 : Prepared 66 37 := Or.inr ⟨base66_37,init66_37⟩
def base66_38 : Nat := baseWord 66 38
theorem init66_38 : initialOK (boxAt 66 38) (cachedGrid 66 38) base66_38 = true ∧
    basicTree 66 38 base66_38 = true := by
  have h : (initialOK (boxAt 66 38) (cachedGrid 66 38) base66_38 &&
      basicTree 66 38 base66_38) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_38 : Prepared 66 38 := Or.inr ⟨base66_38,init66_38⟩
def base66_39 : Nat := baseWord 66 39
theorem init66_39 : initialOK (boxAt 66 39) (cachedGrid 66 39) base66_39 = true ∧
    basicTree 66 39 base66_39 = true := by
  have h : (initialOK (boxAt 66 39) (cachedGrid 66 39) base66_39 &&
      basicTree 66 39 base66_39) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_39 : Prepared 66 39 := Or.inr ⟨base66_39,init66_39⟩
def base66_40 : Nat := baseWord 66 40
theorem init66_40 : initialOK (boxAt 66 40) (cachedGrid 66 40) base66_40 = true ∧
    basicTree 66 40 base66_40 = true := by
  have h : (initialOK (boxAt 66 40) (cachedGrid 66 40) base66_40 &&
      basicTree 66 40 base66_40) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_40 : Prepared 66 40 := Or.inr ⟨base66_40,init66_40⟩
def base66_41 : Nat := baseWord 66 41
theorem init66_41 : initialOK (boxAt 66 41) (cachedGrid 66 41) base66_41 = true ∧
    basicTree 66 41 base66_41 = true := by
  have h : (initialOK (boxAt 66 41) (cachedGrid 66 41) base66_41 &&
      basicTree 66 41 base66_41) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_41 : Prepared 66 41 := Or.inr ⟨base66_41,init66_41⟩
def base66_42 : Nat := baseWord 66 42
theorem init66_42 : initialOK (boxAt 66 42) (cachedGrid 66 42) base66_42 = true ∧
    basicTree 66 42 base66_42 = true := by
  have h : (initialOK (boxAt 66 42) (cachedGrid 66 42) base66_42 &&
      basicTree 66 42 base66_42) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_42 : Prepared 66 42 := Or.inr ⟨base66_42,init66_42⟩
def base66_43 : Nat := baseWord 66 43
theorem init66_43 : initialOK (boxAt 66 43) (cachedGrid 66 43) base66_43 = true ∧
    basicTree 66 43 base66_43 = true := by
  have h : (initialOK (boxAt 66 43) (cachedGrid 66 43) base66_43 &&
      basicTree 66 43 base66_43) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_43 : Prepared 66 43 := Or.inr ⟨base66_43,init66_43⟩
def base66_44 : Nat := baseWord 66 44
theorem init66_44 : initialOK (boxAt 66 44) (cachedGrid 66 44) base66_44 = true ∧
    basicTree 66 44 base66_44 = true := by
  have h : (initialOK (boxAt 66 44) (cachedGrid 66 44) base66_44 &&
      basicTree 66 44 base66_44) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_44 : Prepared 66 44 := Or.inr ⟨base66_44,init66_44⟩
def base66_45 : Nat := baseWord 66 45
theorem init66_45 : initialOK (boxAt 66 45) (cachedGrid 66 45) base66_45 = true ∧
    basicTree 66 45 base66_45 = true := by
  have h : (initialOK (boxAt 66 45) (cachedGrid 66 45) base66_45 &&
      basicTree 66 45 base66_45) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_45 : Prepared 66 45 := Or.inr ⟨base66_45,init66_45⟩
def base66_46 : Nat := baseWord 66 46
theorem init66_46 : initialOK (boxAt 66 46) (cachedGrid 66 46) base66_46 = true ∧
    basicTree 66 46 base66_46 = true := by
  have h : (initialOK (boxAt 66 46) (cachedGrid 66 46) base66_46 &&
      basicTree 66 46 base66_46) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_46 : Prepared 66 46 := Or.inr ⟨base66_46,init66_46⟩
def base66_47 : Nat := baseWord 66 47
theorem init66_47 : initialOK (boxAt 66 47) (cachedGrid 66 47) base66_47 = true ∧
    basicTree 66 47 base66_47 = true := by
  have h : (initialOK (boxAt 66 47) (cachedGrid 66 47) base66_47 &&
      basicTree 66 47 base66_47) = true := by
    rw [basicTree, treeAt_row 66 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep66_47 : Prepared 66 47 := Or.inr ⟨base66_47,init66_47⟩

end Stage8Universal.D512
