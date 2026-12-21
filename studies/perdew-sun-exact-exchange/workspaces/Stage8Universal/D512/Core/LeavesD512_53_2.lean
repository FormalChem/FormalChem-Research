import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base53_32 : Nat := baseWord 53 32
theorem init53_32 : initialOK (boxAt 53 32) (cachedGrid 53 32) base53_32 = true ∧
    basicTree 53 32 base53_32 = true := by
  have h : (initialOK (boxAt 53 32) (cachedGrid 53 32) base53_32 &&
      basicTree 53 32 base53_32) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_32 : Prepared 53 32 := Or.inr ⟨base53_32,init53_32⟩
def base53_33 : Nat := baseWord 53 33
theorem init53_33 : initialOK (boxAt 53 33) (cachedGrid 53 33) base53_33 = true ∧
    basicTree 53 33 base53_33 = true := by
  have h : (initialOK (boxAt 53 33) (cachedGrid 53 33) base53_33 &&
      basicTree 53 33 base53_33) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_33 : Prepared 53 33 := Or.inr ⟨base53_33,init53_33⟩
def base53_34 : Nat := baseWord 53 34
theorem init53_34 : initialOK (boxAt 53 34) (cachedGrid 53 34) base53_34 = true ∧
    basicTree 53 34 base53_34 = true := by
  have h : (initialOK (boxAt 53 34) (cachedGrid 53 34) base53_34 &&
      basicTree 53 34 base53_34) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_34 : Prepared 53 34 := Or.inr ⟨base53_34,init53_34⟩
def base53_35 : Nat := baseWord 53 35
theorem init53_35 : initialOK (boxAt 53 35) (cachedGrid 53 35) base53_35 = true ∧
    basicTree 53 35 base53_35 = true := by
  have h : (initialOK (boxAt 53 35) (cachedGrid 53 35) base53_35 &&
      basicTree 53 35 base53_35) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_35 : Prepared 53 35 := Or.inr ⟨base53_35,init53_35⟩
def base53_36 : Nat := baseWord 53 36
theorem init53_36 : initialOK (boxAt 53 36) (cachedGrid 53 36) base53_36 = true ∧
    basicTree 53 36 base53_36 = true := by
  have h : (initialOK (boxAt 53 36) (cachedGrid 53 36) base53_36 &&
      basicTree 53 36 base53_36) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_36 : Prepared 53 36 := Or.inr ⟨base53_36,init53_36⟩
def base53_37 : Nat := baseWord 53 37
theorem init53_37 : initialOK (boxAt 53 37) (cachedGrid 53 37) base53_37 = true ∧
    basicTree 53 37 base53_37 = true := by
  have h : (initialOK (boxAt 53 37) (cachedGrid 53 37) base53_37 &&
      basicTree 53 37 base53_37) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_37 : Prepared 53 37 := Or.inr ⟨base53_37,init53_37⟩
def base53_38 : Nat := baseWord 53 38
theorem init53_38 : initialOK (boxAt 53 38) (cachedGrid 53 38) base53_38 = true ∧
    basicTree 53 38 base53_38 = true := by
  have h : (initialOK (boxAt 53 38) (cachedGrid 53 38) base53_38 &&
      basicTree 53 38 base53_38) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_38 : Prepared 53 38 := Or.inr ⟨base53_38,init53_38⟩
def base53_39 : Nat := baseWord 53 39
theorem init53_39 : initialOK (boxAt 53 39) (cachedGrid 53 39) base53_39 = true ∧
    basicTree 53 39 base53_39 = true := by
  have h : (initialOK (boxAt 53 39) (cachedGrid 53 39) base53_39 &&
      basicTree 53 39 base53_39) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_39 : Prepared 53 39 := Or.inr ⟨base53_39,init53_39⟩
def base53_40 : Nat := baseWord 53 40
theorem init53_40 : initialOK (boxAt 53 40) (cachedGrid 53 40) base53_40 = true ∧
    basicTree 53 40 base53_40 = true := by
  have h : (initialOK (boxAt 53 40) (cachedGrid 53 40) base53_40 &&
      basicTree 53 40 base53_40) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_40 : Prepared 53 40 := Or.inr ⟨base53_40,init53_40⟩
def base53_41 : Nat := baseWord 53 41
theorem init53_41 : initialOK (boxAt 53 41) (cachedGrid 53 41) base53_41 = true ∧
    basicTree 53 41 base53_41 = true := by
  have h : (initialOK (boxAt 53 41) (cachedGrid 53 41) base53_41 &&
      basicTree 53 41 base53_41) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_41 : Prepared 53 41 := Or.inr ⟨base53_41,init53_41⟩
def base53_42 : Nat := baseWord 53 42
theorem init53_42 : initialOK (boxAt 53 42) (cachedGrid 53 42) base53_42 = true ∧
    basicTree 53 42 base53_42 = true := by
  have h : (initialOK (boxAt 53 42) (cachedGrid 53 42) base53_42 &&
      basicTree 53 42 base53_42) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_42 : Prepared 53 42 := Or.inr ⟨base53_42,init53_42⟩
def base53_43 : Nat := baseWord 53 43
theorem init53_43 : initialOK (boxAt 53 43) (cachedGrid 53 43) base53_43 = true ∧
    basicTree 53 43 base53_43 = true := by
  have h : (initialOK (boxAt 53 43) (cachedGrid 53 43) base53_43 &&
      basicTree 53 43 base53_43) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_43 : Prepared 53 43 := Or.inr ⟨base53_43,init53_43⟩
def base53_44 : Nat := baseWord 53 44
theorem init53_44 : initialOK (boxAt 53 44) (cachedGrid 53 44) base53_44 = true ∧
    basicTree 53 44 base53_44 = true := by
  have h : (initialOK (boxAt 53 44) (cachedGrid 53 44) base53_44 &&
      basicTree 53 44 base53_44) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_44 : Prepared 53 44 := Or.inr ⟨base53_44,init53_44⟩
def base53_45 : Nat := baseWord 53 45
theorem init53_45 : initialOK (boxAt 53 45) (cachedGrid 53 45) base53_45 = true ∧
    basicTree 53 45 base53_45 = true := by
  have h : (initialOK (boxAt 53 45) (cachedGrid 53 45) base53_45 &&
      basicTree 53 45 base53_45) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_45 : Prepared 53 45 := Or.inr ⟨base53_45,init53_45⟩
def base53_46 : Nat := baseWord 53 46
theorem init53_46 : initialOK (boxAt 53 46) (cachedGrid 53 46) base53_46 = true ∧
    basicTree 53 46 base53_46 = true := by
  have h : (initialOK (boxAt 53 46) (cachedGrid 53 46) base53_46 &&
      basicTree 53 46 base53_46) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_46 : Prepared 53 46 := Or.inr ⟨base53_46,init53_46⟩
def base53_47 : Nat := baseWord 53 47
theorem init53_47 : initialOK (boxAt 53 47) (cachedGrid 53 47) base53_47 = true ∧
    basicTree 53 47 base53_47 = true := by
  have h : (initialOK (boxAt 53 47) (cachedGrid 53 47) base53_47 &&
      basicTree 53 47 base53_47) = true := by
    rw [basicTree, treeAt_row 53 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep53_47 : Prepared 53 47 := Or.inr ⟨base53_47,init53_47⟩

end Stage8Universal.D512
