import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base40_32 : Nat := baseWord 40 32
theorem init40_32 : initialOK (boxAt 40 32) (cachedGrid 40 32) base40_32 = true ∧
    basicTree 40 32 base40_32 = true := by
  have h : (initialOK (boxAt 40 32) (cachedGrid 40 32) base40_32 &&
      basicTree 40 32 base40_32) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_32 : Prepared 40 32 := Or.inr ⟨base40_32,init40_32⟩
def base40_33 : Nat := baseWord 40 33
theorem init40_33 : initialOK (boxAt 40 33) (cachedGrid 40 33) base40_33 = true ∧
    basicTree 40 33 base40_33 = true := by
  have h : (initialOK (boxAt 40 33) (cachedGrid 40 33) base40_33 &&
      basicTree 40 33 base40_33) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_33 : Prepared 40 33 := Or.inr ⟨base40_33,init40_33⟩
def base40_34 : Nat := baseWord 40 34
theorem init40_34 : initialOK (boxAt 40 34) (cachedGrid 40 34) base40_34 = true ∧
    basicTree 40 34 base40_34 = true := by
  have h : (initialOK (boxAt 40 34) (cachedGrid 40 34) base40_34 &&
      basicTree 40 34 base40_34) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_34 : Prepared 40 34 := Or.inr ⟨base40_34,init40_34⟩
def base40_35 : Nat := baseWord 40 35
theorem init40_35 : initialOK (boxAt 40 35) (cachedGrid 40 35) base40_35 = true ∧
    basicTree 40 35 base40_35 = true := by
  have h : (initialOK (boxAt 40 35) (cachedGrid 40 35) base40_35 &&
      basicTree 40 35 base40_35) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_35 : Prepared 40 35 := Or.inr ⟨base40_35,init40_35⟩
def base40_36 : Nat := baseWord 40 36
theorem init40_36 : initialOK (boxAt 40 36) (cachedGrid 40 36) base40_36 = true ∧
    basicTree 40 36 base40_36 = true := by
  have h : (initialOK (boxAt 40 36) (cachedGrid 40 36) base40_36 &&
      basicTree 40 36 base40_36) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_36 : Prepared 40 36 := Or.inr ⟨base40_36,init40_36⟩
def base40_37 : Nat := baseWord 40 37
theorem init40_37 : initialOK (boxAt 40 37) (cachedGrid 40 37) base40_37 = true ∧
    basicTree 40 37 base40_37 = true := by
  have h : (initialOK (boxAt 40 37) (cachedGrid 40 37) base40_37 &&
      basicTree 40 37 base40_37) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_37 : Prepared 40 37 := Or.inr ⟨base40_37,init40_37⟩
def base40_38 : Nat := baseWord 40 38
theorem init40_38 : initialOK (boxAt 40 38) (cachedGrid 40 38) base40_38 = true ∧
    basicTree 40 38 base40_38 = true := by
  have h : (initialOK (boxAt 40 38) (cachedGrid 40 38) base40_38 &&
      basicTree 40 38 base40_38) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_38 : Prepared 40 38 := Or.inr ⟨base40_38,init40_38⟩
def base40_39 : Nat := baseWord 40 39
theorem init40_39 : initialOK (boxAt 40 39) (cachedGrid 40 39) base40_39 = true ∧
    basicTree 40 39 base40_39 = true := by
  have h : (initialOK (boxAt 40 39) (cachedGrid 40 39) base40_39 &&
      basicTree 40 39 base40_39) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_39 : Prepared 40 39 := Or.inr ⟨base40_39,init40_39⟩
def base40_40 : Nat := baseWord 40 40
theorem init40_40 : initialOK (boxAt 40 40) (cachedGrid 40 40) base40_40 = true ∧
    basicTree 40 40 base40_40 = true := by
  have h : (initialOK (boxAt 40 40) (cachedGrid 40 40) base40_40 &&
      basicTree 40 40 base40_40) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_40 : Prepared 40 40 := Or.inr ⟨base40_40,init40_40⟩
def base40_41 : Nat := baseWord 40 41
theorem init40_41 : initialOK (boxAt 40 41) (cachedGrid 40 41) base40_41 = true ∧
    basicTree 40 41 base40_41 = true := by
  have h : (initialOK (boxAt 40 41) (cachedGrid 40 41) base40_41 &&
      basicTree 40 41 base40_41) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_41 : Prepared 40 41 := Or.inr ⟨base40_41,init40_41⟩
def base40_42 : Nat := baseWord 40 42
theorem init40_42 : initialOK (boxAt 40 42) (cachedGrid 40 42) base40_42 = true ∧
    basicTree 40 42 base40_42 = true := by
  have h : (initialOK (boxAt 40 42) (cachedGrid 40 42) base40_42 &&
      basicTree 40 42 base40_42) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_42 : Prepared 40 42 := Or.inr ⟨base40_42,init40_42⟩
def base40_43 : Nat := baseWord 40 43
theorem init40_43 : initialOK (boxAt 40 43) (cachedGrid 40 43) base40_43 = true ∧
    basicTree 40 43 base40_43 = true := by
  have h : (initialOK (boxAt 40 43) (cachedGrid 40 43) base40_43 &&
      basicTree 40 43 base40_43) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_43 : Prepared 40 43 := Or.inr ⟨base40_43,init40_43⟩
def base40_44 : Nat := baseWord 40 44
theorem init40_44 : initialOK (boxAt 40 44) (cachedGrid 40 44) base40_44 = true ∧
    basicTree 40 44 base40_44 = true := by
  have h : (initialOK (boxAt 40 44) (cachedGrid 40 44) base40_44 &&
      basicTree 40 44 base40_44) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_44 : Prepared 40 44 := Or.inr ⟨base40_44,init40_44⟩
def base40_45 : Nat := baseWord 40 45
theorem init40_45 : initialOK (boxAt 40 45) (cachedGrid 40 45) base40_45 = true ∧
    basicTree 40 45 base40_45 = true := by
  have h : (initialOK (boxAt 40 45) (cachedGrid 40 45) base40_45 &&
      basicTree 40 45 base40_45) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_45 : Prepared 40 45 := Or.inr ⟨base40_45,init40_45⟩
def base40_46 : Nat := baseWord 40 46
theorem init40_46 : initialOK (boxAt 40 46) (cachedGrid 40 46) base40_46 = true ∧
    basicTree 40 46 base40_46 = true := by
  have h : (initialOK (boxAt 40 46) (cachedGrid 40 46) base40_46 &&
      basicTree 40 46 base40_46) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_46 : Prepared 40 46 := Or.inr ⟨base40_46,init40_46⟩
def base40_47 : Nat := baseWord 40 47
theorem init40_47 : initialOK (boxAt 40 47) (cachedGrid 40 47) base40_47 = true ∧
    basicTree 40 47 base40_47 = true := by
  have h : (initialOK (boxAt 40 47) (cachedGrid 40 47) base40_47 &&
      basicTree 40 47 base40_47) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_47 : Prepared 40 47 := Or.inr ⟨base40_47,init40_47⟩

end Stage8Universal.D512
