import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base51_32 : Nat := baseWord 51 32
theorem init51_32 : initialOK (boxAt 51 32) (cachedGrid 51 32) base51_32 = true ∧
    basicTree 51 32 base51_32 = true := by
  have h : (initialOK (boxAt 51 32) (cachedGrid 51 32) base51_32 &&
      basicTree 51 32 base51_32) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_32 : Prepared 51 32 := Or.inr ⟨base51_32,init51_32⟩
def base51_33 : Nat := baseWord 51 33
theorem init51_33 : initialOK (boxAt 51 33) (cachedGrid 51 33) base51_33 = true ∧
    basicTree 51 33 base51_33 = true := by
  have h : (initialOK (boxAt 51 33) (cachedGrid 51 33) base51_33 &&
      basicTree 51 33 base51_33) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_33 : Prepared 51 33 := Or.inr ⟨base51_33,init51_33⟩
def base51_34 : Nat := baseWord 51 34
theorem init51_34 : initialOK (boxAt 51 34) (cachedGrid 51 34) base51_34 = true ∧
    basicTree 51 34 base51_34 = true := by
  have h : (initialOK (boxAt 51 34) (cachedGrid 51 34) base51_34 &&
      basicTree 51 34 base51_34) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_34 : Prepared 51 34 := Or.inr ⟨base51_34,init51_34⟩
def base51_35 : Nat := baseWord 51 35
theorem init51_35 : initialOK (boxAt 51 35) (cachedGrid 51 35) base51_35 = true ∧
    basicTree 51 35 base51_35 = true := by
  have h : (initialOK (boxAt 51 35) (cachedGrid 51 35) base51_35 &&
      basicTree 51 35 base51_35) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_35 : Prepared 51 35 := Or.inr ⟨base51_35,init51_35⟩
def base51_36 : Nat := baseWord 51 36
theorem init51_36 : initialOK (boxAt 51 36) (cachedGrid 51 36) base51_36 = true ∧
    basicTree 51 36 base51_36 = true := by
  have h : (initialOK (boxAt 51 36) (cachedGrid 51 36) base51_36 &&
      basicTree 51 36 base51_36) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_36 : Prepared 51 36 := Or.inr ⟨base51_36,init51_36⟩
def base51_37 : Nat := baseWord 51 37
theorem init51_37 : initialOK (boxAt 51 37) (cachedGrid 51 37) base51_37 = true ∧
    basicTree 51 37 base51_37 = true := by
  have h : (initialOK (boxAt 51 37) (cachedGrid 51 37) base51_37 &&
      basicTree 51 37 base51_37) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_37 : Prepared 51 37 := Or.inr ⟨base51_37,init51_37⟩
def base51_38 : Nat := baseWord 51 38
theorem init51_38 : initialOK (boxAt 51 38) (cachedGrid 51 38) base51_38 = true ∧
    basicTree 51 38 base51_38 = true := by
  have h : (initialOK (boxAt 51 38) (cachedGrid 51 38) base51_38 &&
      basicTree 51 38 base51_38) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_38 : Prepared 51 38 := Or.inr ⟨base51_38,init51_38⟩
def base51_39 : Nat := baseWord 51 39
theorem init51_39 : initialOK (boxAt 51 39) (cachedGrid 51 39) base51_39 = true ∧
    basicTree 51 39 base51_39 = true := by
  have h : (initialOK (boxAt 51 39) (cachedGrid 51 39) base51_39 &&
      basicTree 51 39 base51_39) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_39 : Prepared 51 39 := Or.inr ⟨base51_39,init51_39⟩
def base51_40 : Nat := baseWord 51 40
theorem init51_40 : initialOK (boxAt 51 40) (cachedGrid 51 40) base51_40 = true ∧
    basicTree 51 40 base51_40 = true := by
  have h : (initialOK (boxAt 51 40) (cachedGrid 51 40) base51_40 &&
      basicTree 51 40 base51_40) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_40 : Prepared 51 40 := Or.inr ⟨base51_40,init51_40⟩
def base51_41 : Nat := baseWord 51 41
theorem init51_41 : initialOK (boxAt 51 41) (cachedGrid 51 41) base51_41 = true ∧
    basicTree 51 41 base51_41 = true := by
  have h : (initialOK (boxAt 51 41) (cachedGrid 51 41) base51_41 &&
      basicTree 51 41 base51_41) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_41 : Prepared 51 41 := Or.inr ⟨base51_41,init51_41⟩
def base51_42 : Nat := baseWord 51 42
theorem init51_42 : initialOK (boxAt 51 42) (cachedGrid 51 42) base51_42 = true ∧
    basicTree 51 42 base51_42 = true := by
  have h : (initialOK (boxAt 51 42) (cachedGrid 51 42) base51_42 &&
      basicTree 51 42 base51_42) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_42 : Prepared 51 42 := Or.inr ⟨base51_42,init51_42⟩
def base51_43 : Nat := baseWord 51 43
theorem init51_43 : initialOK (boxAt 51 43) (cachedGrid 51 43) base51_43 = true ∧
    basicTree 51 43 base51_43 = true := by
  have h : (initialOK (boxAt 51 43) (cachedGrid 51 43) base51_43 &&
      basicTree 51 43 base51_43) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_43 : Prepared 51 43 := Or.inr ⟨base51_43,init51_43⟩
def base51_44 : Nat := baseWord 51 44
theorem init51_44 : initialOK (boxAt 51 44) (cachedGrid 51 44) base51_44 = true ∧
    basicTree 51 44 base51_44 = true := by
  have h : (initialOK (boxAt 51 44) (cachedGrid 51 44) base51_44 &&
      basicTree 51 44 base51_44) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_44 : Prepared 51 44 := Or.inr ⟨base51_44,init51_44⟩
def base51_45 : Nat := baseWord 51 45
theorem init51_45 : initialOK (boxAt 51 45) (cachedGrid 51 45) base51_45 = true ∧
    basicTree 51 45 base51_45 = true := by
  have h : (initialOK (boxAt 51 45) (cachedGrid 51 45) base51_45 &&
      basicTree 51 45 base51_45) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_45 : Prepared 51 45 := Or.inr ⟨base51_45,init51_45⟩
def base51_46 : Nat := baseWord 51 46
theorem init51_46 : initialOK (boxAt 51 46) (cachedGrid 51 46) base51_46 = true ∧
    basicTree 51 46 base51_46 = true := by
  have h : (initialOK (boxAt 51 46) (cachedGrid 51 46) base51_46 &&
      basicTree 51 46 base51_46) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_46 : Prepared 51 46 := Or.inr ⟨base51_46,init51_46⟩
def base51_47 : Nat := baseWord 51 47
theorem init51_47 : initialOK (boxAt 51 47) (cachedGrid 51 47) base51_47 = true ∧
    basicTree 51 47 base51_47 = true := by
  have h : (initialOK (boxAt 51 47) (cachedGrid 51 47) base51_47 &&
      basicTree 51 47 base51_47) = true := by
    rw [basicTree, treeAt_row 51 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep51_47 : Prepared 51 47 := Or.inr ⟨base51_47,init51_47⟩

end Stage8Universal.D512
