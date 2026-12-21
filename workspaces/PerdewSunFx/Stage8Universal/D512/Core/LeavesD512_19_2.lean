import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base19_32 : Nat := baseWord 19 32
theorem init19_32 : initialOK (boxAt 19 32) (cachedGrid 19 32) base19_32 = true ∧
    basicTree 19 32 base19_32 = true := by
  have h : (initialOK (boxAt 19 32) (cachedGrid 19 32) base19_32 &&
      basicTree 19 32 base19_32) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_32 : Prepared 19 32 := Or.inr ⟨base19_32,init19_32⟩
def base19_33 : Nat := baseWord 19 33
theorem init19_33 : initialOK (boxAt 19 33) (cachedGrid 19 33) base19_33 = true ∧
    basicTree 19 33 base19_33 = true := by
  have h : (initialOK (boxAt 19 33) (cachedGrid 19 33) base19_33 &&
      basicTree 19 33 base19_33) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_33 : Prepared 19 33 := Or.inr ⟨base19_33,init19_33⟩
def base19_34 : Nat := baseWord 19 34
theorem init19_34 : initialOK (boxAt 19 34) (cachedGrid 19 34) base19_34 = true ∧
    basicTree 19 34 base19_34 = true := by
  have h : (initialOK (boxAt 19 34) (cachedGrid 19 34) base19_34 &&
      basicTree 19 34 base19_34) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_34 : Prepared 19 34 := Or.inr ⟨base19_34,init19_34⟩
def base19_35 : Nat := baseWord 19 35
theorem init19_35 : initialOK (boxAt 19 35) (cachedGrid 19 35) base19_35 = true ∧
    basicTree 19 35 base19_35 = true := by
  have h : (initialOK (boxAt 19 35) (cachedGrid 19 35) base19_35 &&
      basicTree 19 35 base19_35) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_35 : Prepared 19 35 := Or.inr ⟨base19_35,init19_35⟩
def base19_36 : Nat := baseWord 19 36
theorem init19_36 : initialOK (boxAt 19 36) (cachedGrid 19 36) base19_36 = true ∧
    basicTree 19 36 base19_36 = true := by
  have h : (initialOK (boxAt 19 36) (cachedGrid 19 36) base19_36 &&
      basicTree 19 36 base19_36) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_36 : Prepared 19 36 := Or.inr ⟨base19_36,init19_36⟩
def base19_37 : Nat := baseWord 19 37
theorem init19_37 : initialOK (boxAt 19 37) (cachedGrid 19 37) base19_37 = true ∧
    basicTree 19 37 base19_37 = true := by
  have h : (initialOK (boxAt 19 37) (cachedGrid 19 37) base19_37 &&
      basicTree 19 37 base19_37) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_37 : Prepared 19 37 := Or.inr ⟨base19_37,init19_37⟩
def base19_38 : Nat := baseWord 19 38
theorem init19_38 : initialOK (boxAt 19 38) (cachedGrid 19 38) base19_38 = true ∧
    basicTree 19 38 base19_38 = true := by
  have h : (initialOK (boxAt 19 38) (cachedGrid 19 38) base19_38 &&
      basicTree 19 38 base19_38) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_38 : Prepared 19 38 := Or.inr ⟨base19_38,init19_38⟩
def base19_39 : Nat := baseWord 19 39
theorem init19_39 : initialOK (boxAt 19 39) (cachedGrid 19 39) base19_39 = true ∧
    basicTree 19 39 base19_39 = true := by
  have h : (initialOK (boxAt 19 39) (cachedGrid 19 39) base19_39 &&
      basicTree 19 39 base19_39) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_39 : Prepared 19 39 := Or.inr ⟨base19_39,init19_39⟩
def base19_40 : Nat := baseWord 19 40
theorem init19_40 : initialOK (boxAt 19 40) (cachedGrid 19 40) base19_40 = true ∧
    basicTree 19 40 base19_40 = true := by
  have h : (initialOK (boxAt 19 40) (cachedGrid 19 40) base19_40 &&
      basicTree 19 40 base19_40) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_40 : Prepared 19 40 := Or.inr ⟨base19_40,init19_40⟩
def base19_41 : Nat := baseWord 19 41
theorem init19_41 : initialOK (boxAt 19 41) (cachedGrid 19 41) base19_41 = true ∧
    basicTree 19 41 base19_41 = true := by
  have h : (initialOK (boxAt 19 41) (cachedGrid 19 41) base19_41 &&
      basicTree 19 41 base19_41) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_41 : Prepared 19 41 := Or.inr ⟨base19_41,init19_41⟩
def base19_42 : Nat := baseWord 19 42
theorem init19_42 : initialOK (boxAt 19 42) (cachedGrid 19 42) base19_42 = true ∧
    basicTree 19 42 base19_42 = true := by
  have h : (initialOK (boxAt 19 42) (cachedGrid 19 42) base19_42 &&
      basicTree 19 42 base19_42) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_42 : Prepared 19 42 := Or.inr ⟨base19_42,init19_42⟩
def base19_43 : Nat := baseWord 19 43
theorem init19_43 : initialOK (boxAt 19 43) (cachedGrid 19 43) base19_43 = true ∧
    basicTree 19 43 base19_43 = true := by
  have h : (initialOK (boxAt 19 43) (cachedGrid 19 43) base19_43 &&
      basicTree 19 43 base19_43) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_43 : Prepared 19 43 := Or.inr ⟨base19_43,init19_43⟩
def base19_44 : Nat := baseWord 19 44
theorem init19_44 : initialOK (boxAt 19 44) (cachedGrid 19 44) base19_44 = true ∧
    basicTree 19 44 base19_44 = true := by
  have h : (initialOK (boxAt 19 44) (cachedGrid 19 44) base19_44 &&
      basicTree 19 44 base19_44) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_44 : Prepared 19 44 := Or.inr ⟨base19_44,init19_44⟩
def base19_45 : Nat := baseWord 19 45
theorem init19_45 : initialOK (boxAt 19 45) (cachedGrid 19 45) base19_45 = true ∧
    basicTree 19 45 base19_45 = true := by
  have h : (initialOK (boxAt 19 45) (cachedGrid 19 45) base19_45 &&
      basicTree 19 45 base19_45) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_45 : Prepared 19 45 := Or.inr ⟨base19_45,init19_45⟩
def base19_46 : Nat := baseWord 19 46
theorem init19_46 : initialOK (boxAt 19 46) (cachedGrid 19 46) base19_46 = true ∧
    basicTree 19 46 base19_46 = true := by
  have h : (initialOK (boxAt 19 46) (cachedGrid 19 46) base19_46 &&
      basicTree 19 46 base19_46) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_46 : Prepared 19 46 := Or.inr ⟨base19_46,init19_46⟩
def base19_47 : Nat := baseWord 19 47
theorem init19_47 : initialOK (boxAt 19 47) (cachedGrid 19 47) base19_47 = true ∧
    basicTree 19 47 base19_47 = true := by
  have h : (initialOK (boxAt 19 47) (cachedGrid 19 47) base19_47 &&
      basicTree 19 47 base19_47) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_47 : Prepared 19 47 := Or.inr ⟨base19_47,init19_47⟩

end Stage8Universal.D512
