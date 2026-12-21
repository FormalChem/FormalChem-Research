import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base52_32 : Nat := baseWord 52 32
theorem init52_32 : initialOK (boxAt 52 32) (cachedGrid 52 32) base52_32 = true ∧
    basicTree 52 32 base52_32 = true := by
  have h : (initialOK (boxAt 52 32) (cachedGrid 52 32) base52_32 &&
      basicTree 52 32 base52_32) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_32 : Prepared 52 32 := Or.inr ⟨base52_32,init52_32⟩
def base52_33 : Nat := baseWord 52 33
theorem init52_33 : initialOK (boxAt 52 33) (cachedGrid 52 33) base52_33 = true ∧
    basicTree 52 33 base52_33 = true := by
  have h : (initialOK (boxAt 52 33) (cachedGrid 52 33) base52_33 &&
      basicTree 52 33 base52_33) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_33 : Prepared 52 33 := Or.inr ⟨base52_33,init52_33⟩
def base52_34 : Nat := baseWord 52 34
theorem init52_34 : initialOK (boxAt 52 34) (cachedGrid 52 34) base52_34 = true ∧
    basicTree 52 34 base52_34 = true := by
  have h : (initialOK (boxAt 52 34) (cachedGrid 52 34) base52_34 &&
      basicTree 52 34 base52_34) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_34 : Prepared 52 34 := Or.inr ⟨base52_34,init52_34⟩
def base52_35 : Nat := baseWord 52 35
theorem init52_35 : initialOK (boxAt 52 35) (cachedGrid 52 35) base52_35 = true ∧
    basicTree 52 35 base52_35 = true := by
  have h : (initialOK (boxAt 52 35) (cachedGrid 52 35) base52_35 &&
      basicTree 52 35 base52_35) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_35 : Prepared 52 35 := Or.inr ⟨base52_35,init52_35⟩
def base52_36 : Nat := baseWord 52 36
theorem init52_36 : initialOK (boxAt 52 36) (cachedGrid 52 36) base52_36 = true ∧
    basicTree 52 36 base52_36 = true := by
  have h : (initialOK (boxAt 52 36) (cachedGrid 52 36) base52_36 &&
      basicTree 52 36 base52_36) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_36 : Prepared 52 36 := Or.inr ⟨base52_36,init52_36⟩
def base52_37 : Nat := baseWord 52 37
theorem init52_37 : initialOK (boxAt 52 37) (cachedGrid 52 37) base52_37 = true ∧
    basicTree 52 37 base52_37 = true := by
  have h : (initialOK (boxAt 52 37) (cachedGrid 52 37) base52_37 &&
      basicTree 52 37 base52_37) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_37 : Prepared 52 37 := Or.inr ⟨base52_37,init52_37⟩
def base52_38 : Nat := baseWord 52 38
theorem init52_38 : initialOK (boxAt 52 38) (cachedGrid 52 38) base52_38 = true ∧
    basicTree 52 38 base52_38 = true := by
  have h : (initialOK (boxAt 52 38) (cachedGrid 52 38) base52_38 &&
      basicTree 52 38 base52_38) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_38 : Prepared 52 38 := Or.inr ⟨base52_38,init52_38⟩
def base52_39 : Nat := baseWord 52 39
theorem init52_39 : initialOK (boxAt 52 39) (cachedGrid 52 39) base52_39 = true ∧
    basicTree 52 39 base52_39 = true := by
  have h : (initialOK (boxAt 52 39) (cachedGrid 52 39) base52_39 &&
      basicTree 52 39 base52_39) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_39 : Prepared 52 39 := Or.inr ⟨base52_39,init52_39⟩
def base52_40 : Nat := baseWord 52 40
theorem init52_40 : initialOK (boxAt 52 40) (cachedGrid 52 40) base52_40 = true ∧
    basicTree 52 40 base52_40 = true := by
  have h : (initialOK (boxAt 52 40) (cachedGrid 52 40) base52_40 &&
      basicTree 52 40 base52_40) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_40 : Prepared 52 40 := Or.inr ⟨base52_40,init52_40⟩
def base52_41 : Nat := baseWord 52 41
theorem init52_41 : initialOK (boxAt 52 41) (cachedGrid 52 41) base52_41 = true ∧
    basicTree 52 41 base52_41 = true := by
  have h : (initialOK (boxAt 52 41) (cachedGrid 52 41) base52_41 &&
      basicTree 52 41 base52_41) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_41 : Prepared 52 41 := Or.inr ⟨base52_41,init52_41⟩
def base52_42 : Nat := baseWord 52 42
theorem init52_42 : initialOK (boxAt 52 42) (cachedGrid 52 42) base52_42 = true ∧
    basicTree 52 42 base52_42 = true := by
  have h : (initialOK (boxAt 52 42) (cachedGrid 52 42) base52_42 &&
      basicTree 52 42 base52_42) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_42 : Prepared 52 42 := Or.inr ⟨base52_42,init52_42⟩
def base52_43 : Nat := baseWord 52 43
theorem init52_43 : initialOK (boxAt 52 43) (cachedGrid 52 43) base52_43 = true ∧
    basicTree 52 43 base52_43 = true := by
  have h : (initialOK (boxAt 52 43) (cachedGrid 52 43) base52_43 &&
      basicTree 52 43 base52_43) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_43 : Prepared 52 43 := Or.inr ⟨base52_43,init52_43⟩
def base52_44 : Nat := baseWord 52 44
theorem init52_44 : initialOK (boxAt 52 44) (cachedGrid 52 44) base52_44 = true ∧
    basicTree 52 44 base52_44 = true := by
  have h : (initialOK (boxAt 52 44) (cachedGrid 52 44) base52_44 &&
      basicTree 52 44 base52_44) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_44 : Prepared 52 44 := Or.inr ⟨base52_44,init52_44⟩
def base52_45 : Nat := baseWord 52 45
theorem init52_45 : initialOK (boxAt 52 45) (cachedGrid 52 45) base52_45 = true ∧
    basicTree 52 45 base52_45 = true := by
  have h : (initialOK (boxAt 52 45) (cachedGrid 52 45) base52_45 &&
      basicTree 52 45 base52_45) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_45 : Prepared 52 45 := Or.inr ⟨base52_45,init52_45⟩
def base52_46 : Nat := baseWord 52 46
theorem init52_46 : initialOK (boxAt 52 46) (cachedGrid 52 46) base52_46 = true ∧
    basicTree 52 46 base52_46 = true := by
  have h : (initialOK (boxAt 52 46) (cachedGrid 52 46) base52_46 &&
      basicTree 52 46 base52_46) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_46 : Prepared 52 46 := Or.inr ⟨base52_46,init52_46⟩
def base52_47 : Nat := baseWord 52 47
theorem init52_47 : initialOK (boxAt 52 47) (cachedGrid 52 47) base52_47 = true ∧
    basicTree 52 47 base52_47 = true := by
  have h : (initialOK (boxAt 52 47) (cachedGrid 52 47) base52_47 &&
      basicTree 52 47 base52_47) = true := by
    rw [basicTree, treeAt_row 52 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep52_47 : Prepared 52 47 := Or.inr ⟨base52_47,init52_47⟩

end Stage8Universal.D512
