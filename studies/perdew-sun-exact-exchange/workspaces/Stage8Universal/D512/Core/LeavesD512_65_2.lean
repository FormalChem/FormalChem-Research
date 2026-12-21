import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base65_32 : Nat := baseWord 65 32
theorem init65_32 : initialOK (boxAt 65 32) (cachedGrid 65 32) base65_32 = true ∧
    basicTree 65 32 base65_32 = true := by
  have h : (initialOK (boxAt 65 32) (cachedGrid 65 32) base65_32 &&
      basicTree 65 32 base65_32) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_32 : Prepared 65 32 := Or.inr ⟨base65_32,init65_32⟩
def base65_33 : Nat := baseWord 65 33
theorem init65_33 : initialOK (boxAt 65 33) (cachedGrid 65 33) base65_33 = true ∧
    basicTree 65 33 base65_33 = true := by
  have h : (initialOK (boxAt 65 33) (cachedGrid 65 33) base65_33 &&
      basicTree 65 33 base65_33) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_33 : Prepared 65 33 := Or.inr ⟨base65_33,init65_33⟩
def base65_34 : Nat := baseWord 65 34
theorem init65_34 : initialOK (boxAt 65 34) (cachedGrid 65 34) base65_34 = true ∧
    basicTree 65 34 base65_34 = true := by
  have h : (initialOK (boxAt 65 34) (cachedGrid 65 34) base65_34 &&
      basicTree 65 34 base65_34) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_34 : Prepared 65 34 := Or.inr ⟨base65_34,init65_34⟩
def base65_35 : Nat := baseWord 65 35
theorem init65_35 : initialOK (boxAt 65 35) (cachedGrid 65 35) base65_35 = true ∧
    basicTree 65 35 base65_35 = true := by
  have h : (initialOK (boxAt 65 35) (cachedGrid 65 35) base65_35 &&
      basicTree 65 35 base65_35) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_35 : Prepared 65 35 := Or.inr ⟨base65_35,init65_35⟩
def base65_36 : Nat := baseWord 65 36
theorem init65_36 : initialOK (boxAt 65 36) (cachedGrid 65 36) base65_36 = true ∧
    basicTree 65 36 base65_36 = true := by
  have h : (initialOK (boxAt 65 36) (cachedGrid 65 36) base65_36 &&
      basicTree 65 36 base65_36) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_36 : Prepared 65 36 := Or.inr ⟨base65_36,init65_36⟩
def base65_37 : Nat := baseWord 65 37
theorem init65_37 : initialOK (boxAt 65 37) (cachedGrid 65 37) base65_37 = true ∧
    basicTree 65 37 base65_37 = true := by
  have h : (initialOK (boxAt 65 37) (cachedGrid 65 37) base65_37 &&
      basicTree 65 37 base65_37) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_37 : Prepared 65 37 := Or.inr ⟨base65_37,init65_37⟩
def base65_38 : Nat := baseWord 65 38
theorem init65_38 : initialOK (boxAt 65 38) (cachedGrid 65 38) base65_38 = true ∧
    basicTree 65 38 base65_38 = true := by
  have h : (initialOK (boxAt 65 38) (cachedGrid 65 38) base65_38 &&
      basicTree 65 38 base65_38) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_38 : Prepared 65 38 := Or.inr ⟨base65_38,init65_38⟩
def base65_39 : Nat := baseWord 65 39
theorem init65_39 : initialOK (boxAt 65 39) (cachedGrid 65 39) base65_39 = true ∧
    basicTree 65 39 base65_39 = true := by
  have h : (initialOK (boxAt 65 39) (cachedGrid 65 39) base65_39 &&
      basicTree 65 39 base65_39) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_39 : Prepared 65 39 := Or.inr ⟨base65_39,init65_39⟩
def base65_40 : Nat := baseWord 65 40
theorem init65_40 : initialOK (boxAt 65 40) (cachedGrid 65 40) base65_40 = true ∧
    basicTree 65 40 base65_40 = true := by
  have h : (initialOK (boxAt 65 40) (cachedGrid 65 40) base65_40 &&
      basicTree 65 40 base65_40) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_40 : Prepared 65 40 := Or.inr ⟨base65_40,init65_40⟩
def base65_41 : Nat := baseWord 65 41
theorem init65_41 : initialOK (boxAt 65 41) (cachedGrid 65 41) base65_41 = true ∧
    basicTree 65 41 base65_41 = true := by
  have h : (initialOK (boxAt 65 41) (cachedGrid 65 41) base65_41 &&
      basicTree 65 41 base65_41) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_41 : Prepared 65 41 := Or.inr ⟨base65_41,init65_41⟩
def base65_42 : Nat := baseWord 65 42
theorem init65_42 : initialOK (boxAt 65 42) (cachedGrid 65 42) base65_42 = true ∧
    basicTree 65 42 base65_42 = true := by
  have h : (initialOK (boxAt 65 42) (cachedGrid 65 42) base65_42 &&
      basicTree 65 42 base65_42) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_42 : Prepared 65 42 := Or.inr ⟨base65_42,init65_42⟩
def base65_43 : Nat := baseWord 65 43
theorem init65_43 : initialOK (boxAt 65 43) (cachedGrid 65 43) base65_43 = true ∧
    basicTree 65 43 base65_43 = true := by
  have h : (initialOK (boxAt 65 43) (cachedGrid 65 43) base65_43 &&
      basicTree 65 43 base65_43) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_43 : Prepared 65 43 := Or.inr ⟨base65_43,init65_43⟩
def base65_44 : Nat := baseWord 65 44
theorem init65_44 : initialOK (boxAt 65 44) (cachedGrid 65 44) base65_44 = true ∧
    basicTree 65 44 base65_44 = true := by
  have h : (initialOK (boxAt 65 44) (cachedGrid 65 44) base65_44 &&
      basicTree 65 44 base65_44) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_44 : Prepared 65 44 := Or.inr ⟨base65_44,init65_44⟩
def base65_45 : Nat := baseWord 65 45
theorem init65_45 : initialOK (boxAt 65 45) (cachedGrid 65 45) base65_45 = true ∧
    basicTree 65 45 base65_45 = true := by
  have h : (initialOK (boxAt 65 45) (cachedGrid 65 45) base65_45 &&
      basicTree 65 45 base65_45) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_45 : Prepared 65 45 := Or.inr ⟨base65_45,init65_45⟩
def base65_46 : Nat := baseWord 65 46
theorem init65_46 : initialOK (boxAt 65 46) (cachedGrid 65 46) base65_46 = true ∧
    basicTree 65 46 base65_46 = true := by
  have h : (initialOK (boxAt 65 46) (cachedGrid 65 46) base65_46 &&
      basicTree 65 46 base65_46) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_46 : Prepared 65 46 := Or.inr ⟨base65_46,init65_46⟩
def base65_47 : Nat := baseWord 65 47
theorem init65_47 : initialOK (boxAt 65 47) (cachedGrid 65 47) base65_47 = true ∧
    basicTree 65 47 base65_47 = true := by
  have h : (initialOK (boxAt 65 47) (cachedGrid 65 47) base65_47 &&
      basicTree 65 47 base65_47) = true := by
    rw [basicTree, treeAt_row 65 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep65_47 : Prepared 65 47 := Or.inr ⟨base65_47,init65_47⟩

end Stage8Universal.D512
