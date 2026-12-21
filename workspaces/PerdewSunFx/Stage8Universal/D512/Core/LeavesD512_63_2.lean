import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base63_32 : Nat := baseWord 63 32
theorem init63_32 : initialOK (boxAt 63 32) (cachedGrid 63 32) base63_32 = true ∧
    basicTree 63 32 base63_32 = true := by
  have h : (initialOK (boxAt 63 32) (cachedGrid 63 32) base63_32 &&
      basicTree 63 32 base63_32) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_32 : Prepared 63 32 := Or.inr ⟨base63_32,init63_32⟩
def base63_33 : Nat := baseWord 63 33
theorem init63_33 : initialOK (boxAt 63 33) (cachedGrid 63 33) base63_33 = true ∧
    basicTree 63 33 base63_33 = true := by
  have h : (initialOK (boxAt 63 33) (cachedGrid 63 33) base63_33 &&
      basicTree 63 33 base63_33) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_33 : Prepared 63 33 := Or.inr ⟨base63_33,init63_33⟩
def base63_34 : Nat := baseWord 63 34
theorem init63_34 : initialOK (boxAt 63 34) (cachedGrid 63 34) base63_34 = true ∧
    basicTree 63 34 base63_34 = true := by
  have h : (initialOK (boxAt 63 34) (cachedGrid 63 34) base63_34 &&
      basicTree 63 34 base63_34) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_34 : Prepared 63 34 := Or.inr ⟨base63_34,init63_34⟩
def base63_35 : Nat := baseWord 63 35
theorem init63_35 : initialOK (boxAt 63 35) (cachedGrid 63 35) base63_35 = true ∧
    basicTree 63 35 base63_35 = true := by
  have h : (initialOK (boxAt 63 35) (cachedGrid 63 35) base63_35 &&
      basicTree 63 35 base63_35) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_35 : Prepared 63 35 := Or.inr ⟨base63_35,init63_35⟩
def base63_36 : Nat := baseWord 63 36
theorem init63_36 : initialOK (boxAt 63 36) (cachedGrid 63 36) base63_36 = true ∧
    basicTree 63 36 base63_36 = true := by
  have h : (initialOK (boxAt 63 36) (cachedGrid 63 36) base63_36 &&
      basicTree 63 36 base63_36) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_36 : Prepared 63 36 := Or.inr ⟨base63_36,init63_36⟩
def base63_37 : Nat := baseWord 63 37
theorem init63_37 : initialOK (boxAt 63 37) (cachedGrid 63 37) base63_37 = true ∧
    basicTree 63 37 base63_37 = true := by
  have h : (initialOK (boxAt 63 37) (cachedGrid 63 37) base63_37 &&
      basicTree 63 37 base63_37) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_37 : Prepared 63 37 := Or.inr ⟨base63_37,init63_37⟩
def base63_38 : Nat := baseWord 63 38
theorem init63_38 : initialOK (boxAt 63 38) (cachedGrid 63 38) base63_38 = true ∧
    basicTree 63 38 base63_38 = true := by
  have h : (initialOK (boxAt 63 38) (cachedGrid 63 38) base63_38 &&
      basicTree 63 38 base63_38) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_38 : Prepared 63 38 := Or.inr ⟨base63_38,init63_38⟩
def base63_39 : Nat := baseWord 63 39
theorem init63_39 : initialOK (boxAt 63 39) (cachedGrid 63 39) base63_39 = true ∧
    basicTree 63 39 base63_39 = true := by
  have h : (initialOK (boxAt 63 39) (cachedGrid 63 39) base63_39 &&
      basicTree 63 39 base63_39) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_39 : Prepared 63 39 := Or.inr ⟨base63_39,init63_39⟩
def base63_40 : Nat := baseWord 63 40
theorem init63_40 : initialOK (boxAt 63 40) (cachedGrid 63 40) base63_40 = true ∧
    basicTree 63 40 base63_40 = true := by
  have h : (initialOK (boxAt 63 40) (cachedGrid 63 40) base63_40 &&
      basicTree 63 40 base63_40) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_40 : Prepared 63 40 := Or.inr ⟨base63_40,init63_40⟩
def base63_41 : Nat := baseWord 63 41
theorem init63_41 : initialOK (boxAt 63 41) (cachedGrid 63 41) base63_41 = true ∧
    basicTree 63 41 base63_41 = true := by
  have h : (initialOK (boxAt 63 41) (cachedGrid 63 41) base63_41 &&
      basicTree 63 41 base63_41) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_41 : Prepared 63 41 := Or.inr ⟨base63_41,init63_41⟩
def base63_42 : Nat := baseWord 63 42
theorem init63_42 : initialOK (boxAt 63 42) (cachedGrid 63 42) base63_42 = true ∧
    basicTree 63 42 base63_42 = true := by
  have h : (initialOK (boxAt 63 42) (cachedGrid 63 42) base63_42 &&
      basicTree 63 42 base63_42) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_42 : Prepared 63 42 := Or.inr ⟨base63_42,init63_42⟩
def base63_43 : Nat := baseWord 63 43
theorem init63_43 : initialOK (boxAt 63 43) (cachedGrid 63 43) base63_43 = true ∧
    basicTree 63 43 base63_43 = true := by
  have h : (initialOK (boxAt 63 43) (cachedGrid 63 43) base63_43 &&
      basicTree 63 43 base63_43) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_43 : Prepared 63 43 := Or.inr ⟨base63_43,init63_43⟩
def base63_44 : Nat := baseWord 63 44
theorem init63_44 : initialOK (boxAt 63 44) (cachedGrid 63 44) base63_44 = true ∧
    basicTree 63 44 base63_44 = true := by
  have h : (initialOK (boxAt 63 44) (cachedGrid 63 44) base63_44 &&
      basicTree 63 44 base63_44) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_44 : Prepared 63 44 := Or.inr ⟨base63_44,init63_44⟩
def base63_45 : Nat := baseWord 63 45
theorem init63_45 : initialOK (boxAt 63 45) (cachedGrid 63 45) base63_45 = true ∧
    basicTree 63 45 base63_45 = true := by
  have h : (initialOK (boxAt 63 45) (cachedGrid 63 45) base63_45 &&
      basicTree 63 45 base63_45) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_45 : Prepared 63 45 := Or.inr ⟨base63_45,init63_45⟩
def base63_46 : Nat := baseWord 63 46
theorem init63_46 : initialOK (boxAt 63 46) (cachedGrid 63 46) base63_46 = true ∧
    basicTree 63 46 base63_46 = true := by
  have h : (initialOK (boxAt 63 46) (cachedGrid 63 46) base63_46 &&
      basicTree 63 46 base63_46) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_46 : Prepared 63 46 := Or.inr ⟨base63_46,init63_46⟩
def base63_47 : Nat := baseWord 63 47
theorem init63_47 : initialOK (boxAt 63 47) (cachedGrid 63 47) base63_47 = true ∧
    basicTree 63 47 base63_47 = true := by
  have h : (initialOK (boxAt 63 47) (cachedGrid 63 47) base63_47 &&
      basicTree 63 47 base63_47) = true := by
    rw [basicTree, treeAt_row 63 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep63_47 : Prepared 63 47 := Or.inr ⟨base63_47,init63_47⟩

end Stage8Universal.D512
