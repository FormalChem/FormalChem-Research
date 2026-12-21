import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base2_32 : Nat := baseWord 2 32
theorem init2_32 : initialOK (boxAt 2 32) (cachedGrid 2 32) base2_32 = true ∧
    basicTree 2 32 base2_32 = true := by
  have h : (initialOK (boxAt 2 32) (cachedGrid 2 32) base2_32 &&
      basicTree 2 32 base2_32) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_32 : Prepared 2 32 := Or.inr ⟨base2_32,init2_32⟩
def base2_33 : Nat := baseWord 2 33
theorem init2_33 : initialOK (boxAt 2 33) (cachedGrid 2 33) base2_33 = true ∧
    basicTree 2 33 base2_33 = true := by
  have h : (initialOK (boxAt 2 33) (cachedGrid 2 33) base2_33 &&
      basicTree 2 33 base2_33) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_33 : Prepared 2 33 := Or.inr ⟨base2_33,init2_33⟩
def base2_34 : Nat := baseWord 2 34
theorem init2_34 : initialOK (boxAt 2 34) (cachedGrid 2 34) base2_34 = true ∧
    basicTree 2 34 base2_34 = true := by
  have h : (initialOK (boxAt 2 34) (cachedGrid 2 34) base2_34 &&
      basicTree 2 34 base2_34) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_34 : Prepared 2 34 := Or.inr ⟨base2_34,init2_34⟩
def base2_35 : Nat := baseWord 2 35
theorem init2_35 : initialOK (boxAt 2 35) (cachedGrid 2 35) base2_35 = true ∧
    basicTree 2 35 base2_35 = true := by
  have h : (initialOK (boxAt 2 35) (cachedGrid 2 35) base2_35 &&
      basicTree 2 35 base2_35) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_35 : Prepared 2 35 := Or.inr ⟨base2_35,init2_35⟩
def base2_36 : Nat := baseWord 2 36
theorem init2_36 : initialOK (boxAt 2 36) (cachedGrid 2 36) base2_36 = true ∧
    basicTree 2 36 base2_36 = true := by
  have h : (initialOK (boxAt 2 36) (cachedGrid 2 36) base2_36 &&
      basicTree 2 36 base2_36) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_36 : Prepared 2 36 := Or.inr ⟨base2_36,init2_36⟩
def base2_37 : Nat := baseWord 2 37
theorem init2_37 : initialOK (boxAt 2 37) (cachedGrid 2 37) base2_37 = true ∧
    basicTree 2 37 base2_37 = true := by
  have h : (initialOK (boxAt 2 37) (cachedGrid 2 37) base2_37 &&
      basicTree 2 37 base2_37) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_37 : Prepared 2 37 := Or.inr ⟨base2_37,init2_37⟩
def base2_38 : Nat := baseWord 2 38
theorem init2_38 : initialOK (boxAt 2 38) (cachedGrid 2 38) base2_38 = true ∧
    basicTree 2 38 base2_38 = true := by
  have h : (initialOK (boxAt 2 38) (cachedGrid 2 38) base2_38 &&
      basicTree 2 38 base2_38) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_38 : Prepared 2 38 := Or.inr ⟨base2_38,init2_38⟩
def base2_39 : Nat := baseWord 2 39
theorem init2_39 : initialOK (boxAt 2 39) (cachedGrid 2 39) base2_39 = true ∧
    basicTree 2 39 base2_39 = true := by
  have h : (initialOK (boxAt 2 39) (cachedGrid 2 39) base2_39 &&
      basicTree 2 39 base2_39) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_39 : Prepared 2 39 := Or.inr ⟨base2_39,init2_39⟩
def base2_40 : Nat := baseWord 2 40
theorem init2_40 : initialOK (boxAt 2 40) (cachedGrid 2 40) base2_40 = true ∧
    basicTree 2 40 base2_40 = true := by
  have h : (initialOK (boxAt 2 40) (cachedGrid 2 40) base2_40 &&
      basicTree 2 40 base2_40) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_40 : Prepared 2 40 := Or.inr ⟨base2_40,init2_40⟩
def base2_41 : Nat := baseWord 2 41
theorem init2_41 : initialOK (boxAt 2 41) (cachedGrid 2 41) base2_41 = true ∧
    basicTree 2 41 base2_41 = true := by
  have h : (initialOK (boxAt 2 41) (cachedGrid 2 41) base2_41 &&
      basicTree 2 41 base2_41) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_41 : Prepared 2 41 := Or.inr ⟨base2_41,init2_41⟩
def base2_42 : Nat := baseWord 2 42
theorem init2_42 : initialOK (boxAt 2 42) (cachedGrid 2 42) base2_42 = true ∧
    basicTree 2 42 base2_42 = true := by
  have h : (initialOK (boxAt 2 42) (cachedGrid 2 42) base2_42 &&
      basicTree 2 42 base2_42) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_42 : Prepared 2 42 := Or.inr ⟨base2_42,init2_42⟩
def base2_43 : Nat := baseWord 2 43
theorem init2_43 : initialOK (boxAt 2 43) (cachedGrid 2 43) base2_43 = true ∧
    basicTree 2 43 base2_43 = true := by
  have h : (initialOK (boxAt 2 43) (cachedGrid 2 43) base2_43 &&
      basicTree 2 43 base2_43) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_43 : Prepared 2 43 := Or.inr ⟨base2_43,init2_43⟩
def base2_44 : Nat := baseWord 2 44
theorem init2_44 : initialOK (boxAt 2 44) (cachedGrid 2 44) base2_44 = true ∧
    basicTree 2 44 base2_44 = true := by
  have h : (initialOK (boxAt 2 44) (cachedGrid 2 44) base2_44 &&
      basicTree 2 44 base2_44) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_44 : Prepared 2 44 := Or.inr ⟨base2_44,init2_44⟩
def base2_45 : Nat := baseWord 2 45
theorem init2_45 : initialOK (boxAt 2 45) (cachedGrid 2 45) base2_45 = true ∧
    basicTree 2 45 base2_45 = true := by
  have h : (initialOK (boxAt 2 45) (cachedGrid 2 45) base2_45 &&
      basicTree 2 45 base2_45) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_45 : Prepared 2 45 := Or.inr ⟨base2_45,init2_45⟩
def base2_46 : Nat := baseWord 2 46
theorem init2_46 : initialOK (boxAt 2 46) (cachedGrid 2 46) base2_46 = true ∧
    basicTree 2 46 base2_46 = true := by
  have h : (initialOK (boxAt 2 46) (cachedGrid 2 46) base2_46 &&
      basicTree 2 46 base2_46) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_46 : Prepared 2 46 := Or.inr ⟨base2_46,init2_46⟩
def base2_47 : Nat := baseWord 2 47
theorem init2_47 : initialOK (boxAt 2 47) (cachedGrid 2 47) base2_47 = true ∧
    basicTree 2 47 base2_47 = true := by
  have h : (initialOK (boxAt 2 47) (cachedGrid 2 47) base2_47 &&
      basicTree 2 47 base2_47) = true := by
    rw [basicTree, treeAt_row 2 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep2_47 : Prepared 2 47 := Or.inr ⟨base2_47,init2_47⟩

end Stage8Universal.D512
