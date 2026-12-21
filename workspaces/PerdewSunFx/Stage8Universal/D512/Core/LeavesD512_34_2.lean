import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base34_32 : Nat := baseWord 34 32
theorem init34_32 : initialOK (boxAt 34 32) (cachedGrid 34 32) base34_32 = true ∧
    basicTree 34 32 base34_32 = true := by
  have h : (initialOK (boxAt 34 32) (cachedGrid 34 32) base34_32 &&
      basicTree 34 32 base34_32) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_32 : Prepared 34 32 := Or.inr ⟨base34_32,init34_32⟩
def base34_33 : Nat := baseWord 34 33
theorem init34_33 : initialOK (boxAt 34 33) (cachedGrid 34 33) base34_33 = true ∧
    basicTree 34 33 base34_33 = true := by
  have h : (initialOK (boxAt 34 33) (cachedGrid 34 33) base34_33 &&
      basicTree 34 33 base34_33) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_33 : Prepared 34 33 := Or.inr ⟨base34_33,init34_33⟩
def base34_34 : Nat := baseWord 34 34
theorem init34_34 : initialOK (boxAt 34 34) (cachedGrid 34 34) base34_34 = true ∧
    basicTree 34 34 base34_34 = true := by
  have h : (initialOK (boxAt 34 34) (cachedGrid 34 34) base34_34 &&
      basicTree 34 34 base34_34) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_34 : Prepared 34 34 := Or.inr ⟨base34_34,init34_34⟩
def base34_35 : Nat := baseWord 34 35
theorem init34_35 : initialOK (boxAt 34 35) (cachedGrid 34 35) base34_35 = true ∧
    basicTree 34 35 base34_35 = true := by
  have h : (initialOK (boxAt 34 35) (cachedGrid 34 35) base34_35 &&
      basicTree 34 35 base34_35) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_35 : Prepared 34 35 := Or.inr ⟨base34_35,init34_35⟩
def base34_36 : Nat := baseWord 34 36
theorem init34_36 : initialOK (boxAt 34 36) (cachedGrid 34 36) base34_36 = true ∧
    basicTree 34 36 base34_36 = true := by
  have h : (initialOK (boxAt 34 36) (cachedGrid 34 36) base34_36 &&
      basicTree 34 36 base34_36) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_36 : Prepared 34 36 := Or.inr ⟨base34_36,init34_36⟩
def base34_37 : Nat := baseWord 34 37
theorem init34_37 : initialOK (boxAt 34 37) (cachedGrid 34 37) base34_37 = true ∧
    basicTree 34 37 base34_37 = true := by
  have h : (initialOK (boxAt 34 37) (cachedGrid 34 37) base34_37 &&
      basicTree 34 37 base34_37) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_37 : Prepared 34 37 := Or.inr ⟨base34_37,init34_37⟩
def base34_38 : Nat := baseWord 34 38
theorem init34_38 : initialOK (boxAt 34 38) (cachedGrid 34 38) base34_38 = true ∧
    basicTree 34 38 base34_38 = true := by
  have h : (initialOK (boxAt 34 38) (cachedGrid 34 38) base34_38 &&
      basicTree 34 38 base34_38) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_38 : Prepared 34 38 := Or.inr ⟨base34_38,init34_38⟩
def base34_39 : Nat := baseWord 34 39
theorem init34_39 : initialOK (boxAt 34 39) (cachedGrid 34 39) base34_39 = true ∧
    basicTree 34 39 base34_39 = true := by
  have h : (initialOK (boxAt 34 39) (cachedGrid 34 39) base34_39 &&
      basicTree 34 39 base34_39) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_39 : Prepared 34 39 := Or.inr ⟨base34_39,init34_39⟩
def base34_40 : Nat := baseWord 34 40
theorem init34_40 : initialOK (boxAt 34 40) (cachedGrid 34 40) base34_40 = true ∧
    basicTree 34 40 base34_40 = true := by
  have h : (initialOK (boxAt 34 40) (cachedGrid 34 40) base34_40 &&
      basicTree 34 40 base34_40) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_40 : Prepared 34 40 := Or.inr ⟨base34_40,init34_40⟩
def base34_41 : Nat := baseWord 34 41
theorem init34_41 : initialOK (boxAt 34 41) (cachedGrid 34 41) base34_41 = true ∧
    basicTree 34 41 base34_41 = true := by
  have h : (initialOK (boxAt 34 41) (cachedGrid 34 41) base34_41 &&
      basicTree 34 41 base34_41) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_41 : Prepared 34 41 := Or.inr ⟨base34_41,init34_41⟩
def base34_42 : Nat := baseWord 34 42
theorem init34_42 : initialOK (boxAt 34 42) (cachedGrid 34 42) base34_42 = true ∧
    basicTree 34 42 base34_42 = true := by
  have h : (initialOK (boxAt 34 42) (cachedGrid 34 42) base34_42 &&
      basicTree 34 42 base34_42) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_42 : Prepared 34 42 := Or.inr ⟨base34_42,init34_42⟩
def base34_43 : Nat := baseWord 34 43
theorem init34_43 : initialOK (boxAt 34 43) (cachedGrid 34 43) base34_43 = true ∧
    basicTree 34 43 base34_43 = true := by
  have h : (initialOK (boxAt 34 43) (cachedGrid 34 43) base34_43 &&
      basicTree 34 43 base34_43) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_43 : Prepared 34 43 := Or.inr ⟨base34_43,init34_43⟩
def base34_44 : Nat := baseWord 34 44
theorem init34_44 : initialOK (boxAt 34 44) (cachedGrid 34 44) base34_44 = true ∧
    basicTree 34 44 base34_44 = true := by
  have h : (initialOK (boxAt 34 44) (cachedGrid 34 44) base34_44 &&
      basicTree 34 44 base34_44) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_44 : Prepared 34 44 := Or.inr ⟨base34_44,init34_44⟩
def base34_45 : Nat := baseWord 34 45
theorem init34_45 : initialOK (boxAt 34 45) (cachedGrid 34 45) base34_45 = true ∧
    basicTree 34 45 base34_45 = true := by
  have h : (initialOK (boxAt 34 45) (cachedGrid 34 45) base34_45 &&
      basicTree 34 45 base34_45) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_45 : Prepared 34 45 := Or.inr ⟨base34_45,init34_45⟩
def base34_46 : Nat := baseWord 34 46
theorem init34_46 : initialOK (boxAt 34 46) (cachedGrid 34 46) base34_46 = true ∧
    basicTree 34 46 base34_46 = true := by
  have h : (initialOK (boxAt 34 46) (cachedGrid 34 46) base34_46 &&
      basicTree 34 46 base34_46) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_46 : Prepared 34 46 := Or.inr ⟨base34_46,init34_46⟩
def base34_47 : Nat := baseWord 34 47
theorem init34_47 : initialOK (boxAt 34 47) (cachedGrid 34 47) base34_47 = true ∧
    basicTree 34 47 base34_47 = true := by
  have h : (initialOK (boxAt 34 47) (cachedGrid 34 47) base34_47 &&
      basicTree 34 47 base34_47) = true := by
    rw [basicTree, treeAt_row 34 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep34_47 : Prepared 34 47 := Or.inr ⟨base34_47,init34_47⟩

end Stage8Universal.D512
