import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base42_32 : Nat := baseWord 42 32
theorem init42_32 : initialOK (boxAt 42 32) (cachedGrid 42 32) base42_32 = true ∧
    basicTree 42 32 base42_32 = true := by
  have h : (initialOK (boxAt 42 32) (cachedGrid 42 32) base42_32 &&
      basicTree 42 32 base42_32) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_32 : Prepared 42 32 := Or.inr ⟨base42_32,init42_32⟩
def base42_33 : Nat := baseWord 42 33
theorem init42_33 : initialOK (boxAt 42 33) (cachedGrid 42 33) base42_33 = true ∧
    basicTree 42 33 base42_33 = true := by
  have h : (initialOK (boxAt 42 33) (cachedGrid 42 33) base42_33 &&
      basicTree 42 33 base42_33) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_33 : Prepared 42 33 := Or.inr ⟨base42_33,init42_33⟩
def base42_34 : Nat := baseWord 42 34
theorem init42_34 : initialOK (boxAt 42 34) (cachedGrid 42 34) base42_34 = true ∧
    basicTree 42 34 base42_34 = true := by
  have h : (initialOK (boxAt 42 34) (cachedGrid 42 34) base42_34 &&
      basicTree 42 34 base42_34) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_34 : Prepared 42 34 := Or.inr ⟨base42_34,init42_34⟩
def base42_35 : Nat := baseWord 42 35
theorem init42_35 : initialOK (boxAt 42 35) (cachedGrid 42 35) base42_35 = true ∧
    basicTree 42 35 base42_35 = true := by
  have h : (initialOK (boxAt 42 35) (cachedGrid 42 35) base42_35 &&
      basicTree 42 35 base42_35) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_35 : Prepared 42 35 := Or.inr ⟨base42_35,init42_35⟩
def base42_36 : Nat := baseWord 42 36
theorem init42_36 : initialOK (boxAt 42 36) (cachedGrid 42 36) base42_36 = true ∧
    basicTree 42 36 base42_36 = true := by
  have h : (initialOK (boxAt 42 36) (cachedGrid 42 36) base42_36 &&
      basicTree 42 36 base42_36) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_36 : Prepared 42 36 := Or.inr ⟨base42_36,init42_36⟩
def base42_37 : Nat := baseWord 42 37
theorem init42_37 : initialOK (boxAt 42 37) (cachedGrid 42 37) base42_37 = true ∧
    basicTree 42 37 base42_37 = true := by
  have h : (initialOK (boxAt 42 37) (cachedGrid 42 37) base42_37 &&
      basicTree 42 37 base42_37) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_37 : Prepared 42 37 := Or.inr ⟨base42_37,init42_37⟩
def base42_38 : Nat := baseWord 42 38
theorem init42_38 : initialOK (boxAt 42 38) (cachedGrid 42 38) base42_38 = true ∧
    basicTree 42 38 base42_38 = true := by
  have h : (initialOK (boxAt 42 38) (cachedGrid 42 38) base42_38 &&
      basicTree 42 38 base42_38) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_38 : Prepared 42 38 := Or.inr ⟨base42_38,init42_38⟩
def base42_39 : Nat := baseWord 42 39
theorem init42_39 : initialOK (boxAt 42 39) (cachedGrid 42 39) base42_39 = true ∧
    basicTree 42 39 base42_39 = true := by
  have h : (initialOK (boxAt 42 39) (cachedGrid 42 39) base42_39 &&
      basicTree 42 39 base42_39) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_39 : Prepared 42 39 := Or.inr ⟨base42_39,init42_39⟩
def base42_40 : Nat := baseWord 42 40
theorem init42_40 : initialOK (boxAt 42 40) (cachedGrid 42 40) base42_40 = true ∧
    basicTree 42 40 base42_40 = true := by
  have h : (initialOK (boxAt 42 40) (cachedGrid 42 40) base42_40 &&
      basicTree 42 40 base42_40) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_40 : Prepared 42 40 := Or.inr ⟨base42_40,init42_40⟩
def base42_41 : Nat := baseWord 42 41
theorem init42_41 : initialOK (boxAt 42 41) (cachedGrid 42 41) base42_41 = true ∧
    basicTree 42 41 base42_41 = true := by
  have h : (initialOK (boxAt 42 41) (cachedGrid 42 41) base42_41 &&
      basicTree 42 41 base42_41) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_41 : Prepared 42 41 := Or.inr ⟨base42_41,init42_41⟩
def base42_42 : Nat := baseWord 42 42
theorem init42_42 : initialOK (boxAt 42 42) (cachedGrid 42 42) base42_42 = true ∧
    basicTree 42 42 base42_42 = true := by
  have h : (initialOK (boxAt 42 42) (cachedGrid 42 42) base42_42 &&
      basicTree 42 42 base42_42) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_42 : Prepared 42 42 := Or.inr ⟨base42_42,init42_42⟩
def base42_43 : Nat := baseWord 42 43
theorem init42_43 : initialOK (boxAt 42 43) (cachedGrid 42 43) base42_43 = true ∧
    basicTree 42 43 base42_43 = true := by
  have h : (initialOK (boxAt 42 43) (cachedGrid 42 43) base42_43 &&
      basicTree 42 43 base42_43) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_43 : Prepared 42 43 := Or.inr ⟨base42_43,init42_43⟩
def base42_44 : Nat := baseWord 42 44
theorem init42_44 : initialOK (boxAt 42 44) (cachedGrid 42 44) base42_44 = true ∧
    basicTree 42 44 base42_44 = true := by
  have h : (initialOK (boxAt 42 44) (cachedGrid 42 44) base42_44 &&
      basicTree 42 44 base42_44) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_44 : Prepared 42 44 := Or.inr ⟨base42_44,init42_44⟩
def base42_45 : Nat := baseWord 42 45
theorem init42_45 : initialOK (boxAt 42 45) (cachedGrid 42 45) base42_45 = true ∧
    basicTree 42 45 base42_45 = true := by
  have h : (initialOK (boxAt 42 45) (cachedGrid 42 45) base42_45 &&
      basicTree 42 45 base42_45) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_45 : Prepared 42 45 := Or.inr ⟨base42_45,init42_45⟩
def base42_46 : Nat := baseWord 42 46
theorem init42_46 : initialOK (boxAt 42 46) (cachedGrid 42 46) base42_46 = true ∧
    basicTree 42 46 base42_46 = true := by
  have h : (initialOK (boxAt 42 46) (cachedGrid 42 46) base42_46 &&
      basicTree 42 46 base42_46) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_46 : Prepared 42 46 := Or.inr ⟨base42_46,init42_46⟩
def base42_47 : Nat := baseWord 42 47
theorem init42_47 : initialOK (boxAt 42 47) (cachedGrid 42 47) base42_47 = true ∧
    basicTree 42 47 base42_47 = true := by
  have h : (initialOK (boxAt 42 47) (cachedGrid 42 47) base42_47 &&
      basicTree 42 47 base42_47) = true := by
    rw [basicTree, treeAt_row 42 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep42_47 : Prepared 42 47 := Or.inr ⟨base42_47,init42_47⟩

end Stage8Universal.D512
