import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base54_32 : Nat := baseWord 54 32
theorem init54_32 : initialOK (boxAt 54 32) (cachedGrid 54 32) base54_32 = true ∧
    basicTree 54 32 base54_32 = true := by
  have h : (initialOK (boxAt 54 32) (cachedGrid 54 32) base54_32 &&
      basicTree 54 32 base54_32) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_32 : Prepared 54 32 := Or.inr ⟨base54_32,init54_32⟩
def base54_33 : Nat := baseWord 54 33
theorem init54_33 : initialOK (boxAt 54 33) (cachedGrid 54 33) base54_33 = true ∧
    basicTree 54 33 base54_33 = true := by
  have h : (initialOK (boxAt 54 33) (cachedGrid 54 33) base54_33 &&
      basicTree 54 33 base54_33) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_33 : Prepared 54 33 := Or.inr ⟨base54_33,init54_33⟩
def base54_34 : Nat := baseWord 54 34
theorem init54_34 : initialOK (boxAt 54 34) (cachedGrid 54 34) base54_34 = true ∧
    basicTree 54 34 base54_34 = true := by
  have h : (initialOK (boxAt 54 34) (cachedGrid 54 34) base54_34 &&
      basicTree 54 34 base54_34) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_34 : Prepared 54 34 := Or.inr ⟨base54_34,init54_34⟩
def base54_35 : Nat := baseWord 54 35
theorem init54_35 : initialOK (boxAt 54 35) (cachedGrid 54 35) base54_35 = true ∧
    basicTree 54 35 base54_35 = true := by
  have h : (initialOK (boxAt 54 35) (cachedGrid 54 35) base54_35 &&
      basicTree 54 35 base54_35) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_35 : Prepared 54 35 := Or.inr ⟨base54_35,init54_35⟩
def base54_36 : Nat := baseWord 54 36
theorem init54_36 : initialOK (boxAt 54 36) (cachedGrid 54 36) base54_36 = true ∧
    basicTree 54 36 base54_36 = true := by
  have h : (initialOK (boxAt 54 36) (cachedGrid 54 36) base54_36 &&
      basicTree 54 36 base54_36) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_36 : Prepared 54 36 := Or.inr ⟨base54_36,init54_36⟩
def base54_37 : Nat := baseWord 54 37
theorem init54_37 : initialOK (boxAt 54 37) (cachedGrid 54 37) base54_37 = true ∧
    basicTree 54 37 base54_37 = true := by
  have h : (initialOK (boxAt 54 37) (cachedGrid 54 37) base54_37 &&
      basicTree 54 37 base54_37) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_37 : Prepared 54 37 := Or.inr ⟨base54_37,init54_37⟩
def base54_38 : Nat := baseWord 54 38
theorem init54_38 : initialOK (boxAt 54 38) (cachedGrid 54 38) base54_38 = true ∧
    basicTree 54 38 base54_38 = true := by
  have h : (initialOK (boxAt 54 38) (cachedGrid 54 38) base54_38 &&
      basicTree 54 38 base54_38) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_38 : Prepared 54 38 := Or.inr ⟨base54_38,init54_38⟩
def base54_39 : Nat := baseWord 54 39
theorem init54_39 : initialOK (boxAt 54 39) (cachedGrid 54 39) base54_39 = true ∧
    basicTree 54 39 base54_39 = true := by
  have h : (initialOK (boxAt 54 39) (cachedGrid 54 39) base54_39 &&
      basicTree 54 39 base54_39) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_39 : Prepared 54 39 := Or.inr ⟨base54_39,init54_39⟩
def base54_40 : Nat := baseWord 54 40
theorem init54_40 : initialOK (boxAt 54 40) (cachedGrid 54 40) base54_40 = true ∧
    basicTree 54 40 base54_40 = true := by
  have h : (initialOK (boxAt 54 40) (cachedGrid 54 40) base54_40 &&
      basicTree 54 40 base54_40) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_40 : Prepared 54 40 := Or.inr ⟨base54_40,init54_40⟩
def base54_41 : Nat := baseWord 54 41
theorem init54_41 : initialOK (boxAt 54 41) (cachedGrid 54 41) base54_41 = true ∧
    basicTree 54 41 base54_41 = true := by
  have h : (initialOK (boxAt 54 41) (cachedGrid 54 41) base54_41 &&
      basicTree 54 41 base54_41) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_41 : Prepared 54 41 := Or.inr ⟨base54_41,init54_41⟩
def base54_42 : Nat := baseWord 54 42
theorem init54_42 : initialOK (boxAt 54 42) (cachedGrid 54 42) base54_42 = true ∧
    basicTree 54 42 base54_42 = true := by
  have h : (initialOK (boxAt 54 42) (cachedGrid 54 42) base54_42 &&
      basicTree 54 42 base54_42) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_42 : Prepared 54 42 := Or.inr ⟨base54_42,init54_42⟩
def base54_43 : Nat := baseWord 54 43
theorem init54_43 : initialOK (boxAt 54 43) (cachedGrid 54 43) base54_43 = true ∧
    basicTree 54 43 base54_43 = true := by
  have h : (initialOK (boxAt 54 43) (cachedGrid 54 43) base54_43 &&
      basicTree 54 43 base54_43) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_43 : Prepared 54 43 := Or.inr ⟨base54_43,init54_43⟩
def base54_44 : Nat := baseWord 54 44
theorem init54_44 : initialOK (boxAt 54 44) (cachedGrid 54 44) base54_44 = true ∧
    basicTree 54 44 base54_44 = true := by
  have h : (initialOK (boxAt 54 44) (cachedGrid 54 44) base54_44 &&
      basicTree 54 44 base54_44) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_44 : Prepared 54 44 := Or.inr ⟨base54_44,init54_44⟩
def base54_45 : Nat := baseWord 54 45
theorem init54_45 : initialOK (boxAt 54 45) (cachedGrid 54 45) base54_45 = true ∧
    basicTree 54 45 base54_45 = true := by
  have h : (initialOK (boxAt 54 45) (cachedGrid 54 45) base54_45 &&
      basicTree 54 45 base54_45) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_45 : Prepared 54 45 := Or.inr ⟨base54_45,init54_45⟩
def base54_46 : Nat := baseWord 54 46
theorem init54_46 : initialOK (boxAt 54 46) (cachedGrid 54 46) base54_46 = true ∧
    basicTree 54 46 base54_46 = true := by
  have h : (initialOK (boxAt 54 46) (cachedGrid 54 46) base54_46 &&
      basicTree 54 46 base54_46) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_46 : Prepared 54 46 := Or.inr ⟨base54_46,init54_46⟩
def base54_47 : Nat := baseWord 54 47
theorem init54_47 : initialOK (boxAt 54 47) (cachedGrid 54 47) base54_47 = true ∧
    basicTree 54 47 base54_47 = true := by
  have h : (initialOK (boxAt 54 47) (cachedGrid 54 47) base54_47 &&
      basicTree 54 47 base54_47) = true := by
    rw [basicTree, treeAt_row 54 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep54_47 : Prepared 54 47 := Or.inr ⟨base54_47,init54_47⟩

end Stage8Universal.D512
