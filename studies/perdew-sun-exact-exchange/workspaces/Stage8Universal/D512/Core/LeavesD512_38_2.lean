import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base38_32 : Nat := baseWord 38 32
theorem init38_32 : initialOK (boxAt 38 32) (cachedGrid 38 32) base38_32 = true ∧
    basicTree 38 32 base38_32 = true := by
  have h : (initialOK (boxAt 38 32) (cachedGrid 38 32) base38_32 &&
      basicTree 38 32 base38_32) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_32 : Prepared 38 32 := Or.inr ⟨base38_32,init38_32⟩
def base38_33 : Nat := baseWord 38 33
theorem init38_33 : initialOK (boxAt 38 33) (cachedGrid 38 33) base38_33 = true ∧
    basicTree 38 33 base38_33 = true := by
  have h : (initialOK (boxAt 38 33) (cachedGrid 38 33) base38_33 &&
      basicTree 38 33 base38_33) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_33 : Prepared 38 33 := Or.inr ⟨base38_33,init38_33⟩
def base38_34 : Nat := baseWord 38 34
theorem init38_34 : initialOK (boxAt 38 34) (cachedGrid 38 34) base38_34 = true ∧
    basicTree 38 34 base38_34 = true := by
  have h : (initialOK (boxAt 38 34) (cachedGrid 38 34) base38_34 &&
      basicTree 38 34 base38_34) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_34 : Prepared 38 34 := Or.inr ⟨base38_34,init38_34⟩
def base38_35 : Nat := baseWord 38 35
theorem init38_35 : initialOK (boxAt 38 35) (cachedGrid 38 35) base38_35 = true ∧
    basicTree 38 35 base38_35 = true := by
  have h : (initialOK (boxAt 38 35) (cachedGrid 38 35) base38_35 &&
      basicTree 38 35 base38_35) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_35 : Prepared 38 35 := Or.inr ⟨base38_35,init38_35⟩
def base38_36 : Nat := baseWord 38 36
theorem init38_36 : initialOK (boxAt 38 36) (cachedGrid 38 36) base38_36 = true ∧
    basicTree 38 36 base38_36 = true := by
  have h : (initialOK (boxAt 38 36) (cachedGrid 38 36) base38_36 &&
      basicTree 38 36 base38_36) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_36 : Prepared 38 36 := Or.inr ⟨base38_36,init38_36⟩
def base38_37 : Nat := baseWord 38 37
theorem init38_37 : initialOK (boxAt 38 37) (cachedGrid 38 37) base38_37 = true ∧
    basicTree 38 37 base38_37 = true := by
  have h : (initialOK (boxAt 38 37) (cachedGrid 38 37) base38_37 &&
      basicTree 38 37 base38_37) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_37 : Prepared 38 37 := Or.inr ⟨base38_37,init38_37⟩
def base38_38 : Nat := baseWord 38 38
theorem init38_38 : initialOK (boxAt 38 38) (cachedGrid 38 38) base38_38 = true ∧
    basicTree 38 38 base38_38 = true := by
  have h : (initialOK (boxAt 38 38) (cachedGrid 38 38) base38_38 &&
      basicTree 38 38 base38_38) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_38 : Prepared 38 38 := Or.inr ⟨base38_38,init38_38⟩
def base38_39 : Nat := baseWord 38 39
theorem init38_39 : initialOK (boxAt 38 39) (cachedGrid 38 39) base38_39 = true ∧
    basicTree 38 39 base38_39 = true := by
  have h : (initialOK (boxAt 38 39) (cachedGrid 38 39) base38_39 &&
      basicTree 38 39 base38_39) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_39 : Prepared 38 39 := Or.inr ⟨base38_39,init38_39⟩
def base38_40 : Nat := baseWord 38 40
theorem init38_40 : initialOK (boxAt 38 40) (cachedGrid 38 40) base38_40 = true ∧
    basicTree 38 40 base38_40 = true := by
  have h : (initialOK (boxAt 38 40) (cachedGrid 38 40) base38_40 &&
      basicTree 38 40 base38_40) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_40 : Prepared 38 40 := Or.inr ⟨base38_40,init38_40⟩
def base38_41 : Nat := baseWord 38 41
theorem init38_41 : initialOK (boxAt 38 41) (cachedGrid 38 41) base38_41 = true ∧
    basicTree 38 41 base38_41 = true := by
  have h : (initialOK (boxAt 38 41) (cachedGrid 38 41) base38_41 &&
      basicTree 38 41 base38_41) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_41 : Prepared 38 41 := Or.inr ⟨base38_41,init38_41⟩
def base38_42 : Nat := baseWord 38 42
theorem init38_42 : initialOK (boxAt 38 42) (cachedGrid 38 42) base38_42 = true ∧
    basicTree 38 42 base38_42 = true := by
  have h : (initialOK (boxAt 38 42) (cachedGrid 38 42) base38_42 &&
      basicTree 38 42 base38_42) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_42 : Prepared 38 42 := Or.inr ⟨base38_42,init38_42⟩
def base38_43 : Nat := baseWord 38 43
theorem init38_43 : initialOK (boxAt 38 43) (cachedGrid 38 43) base38_43 = true ∧
    basicTree 38 43 base38_43 = true := by
  have h : (initialOK (boxAt 38 43) (cachedGrid 38 43) base38_43 &&
      basicTree 38 43 base38_43) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_43 : Prepared 38 43 := Or.inr ⟨base38_43,init38_43⟩
def base38_44 : Nat := baseWord 38 44
theorem init38_44 : initialOK (boxAt 38 44) (cachedGrid 38 44) base38_44 = true ∧
    basicTree 38 44 base38_44 = true := by
  have h : (initialOK (boxAt 38 44) (cachedGrid 38 44) base38_44 &&
      basicTree 38 44 base38_44) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_44 : Prepared 38 44 := Or.inr ⟨base38_44,init38_44⟩
def base38_45 : Nat := baseWord 38 45
theorem init38_45 : initialOK (boxAt 38 45) (cachedGrid 38 45) base38_45 = true ∧
    basicTree 38 45 base38_45 = true := by
  have h : (initialOK (boxAt 38 45) (cachedGrid 38 45) base38_45 &&
      basicTree 38 45 base38_45) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_45 : Prepared 38 45 := Or.inr ⟨base38_45,init38_45⟩
def base38_46 : Nat := baseWord 38 46
theorem init38_46 : initialOK (boxAt 38 46) (cachedGrid 38 46) base38_46 = true ∧
    basicTree 38 46 base38_46 = true := by
  have h : (initialOK (boxAt 38 46) (cachedGrid 38 46) base38_46 &&
      basicTree 38 46 base38_46) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_46 : Prepared 38 46 := Or.inr ⟨base38_46,init38_46⟩
def base38_47 : Nat := baseWord 38 47
theorem init38_47 : initialOK (boxAt 38 47) (cachedGrid 38 47) base38_47 = true ∧
    basicTree 38 47 base38_47 = true := by
  have h : (initialOK (boxAt 38 47) (cachedGrid 38 47) base38_47 &&
      basicTree 38 47 base38_47) = true := by
    rw [basicTree, treeAt_row 38 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep38_47 : Prepared 38 47 := Or.inr ⟨base38_47,init38_47⟩

end Stage8Universal.D512
