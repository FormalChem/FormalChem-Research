import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base12_32 : Nat := baseWord 12 32
theorem init12_32 : initialOK (boxAt 12 32) (cachedGrid 12 32) base12_32 = true ∧
    basicTree 12 32 base12_32 = true := by
  have h : (initialOK (boxAt 12 32) (cachedGrid 12 32) base12_32 &&
      basicTree 12 32 base12_32) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_32 : Prepared 12 32 := Or.inr ⟨base12_32,init12_32⟩
def base12_33 : Nat := baseWord 12 33
theorem init12_33 : initialOK (boxAt 12 33) (cachedGrid 12 33) base12_33 = true ∧
    basicTree 12 33 base12_33 = true := by
  have h : (initialOK (boxAt 12 33) (cachedGrid 12 33) base12_33 &&
      basicTree 12 33 base12_33) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_33 : Prepared 12 33 := Or.inr ⟨base12_33,init12_33⟩
def base12_34 : Nat := baseWord 12 34
theorem init12_34 : initialOK (boxAt 12 34) (cachedGrid 12 34) base12_34 = true ∧
    basicTree 12 34 base12_34 = true := by
  have h : (initialOK (boxAt 12 34) (cachedGrid 12 34) base12_34 &&
      basicTree 12 34 base12_34) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_34 : Prepared 12 34 := Or.inr ⟨base12_34,init12_34⟩
def base12_35 : Nat := baseWord 12 35
theorem init12_35 : initialOK (boxAt 12 35) (cachedGrid 12 35) base12_35 = true ∧
    basicTree 12 35 base12_35 = true := by
  have h : (initialOK (boxAt 12 35) (cachedGrid 12 35) base12_35 &&
      basicTree 12 35 base12_35) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_35 : Prepared 12 35 := Or.inr ⟨base12_35,init12_35⟩
def base12_36 : Nat := baseWord 12 36
theorem init12_36 : initialOK (boxAt 12 36) (cachedGrid 12 36) base12_36 = true ∧
    basicTree 12 36 base12_36 = true := by
  have h : (initialOK (boxAt 12 36) (cachedGrid 12 36) base12_36 &&
      basicTree 12 36 base12_36) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_36 : Prepared 12 36 := Or.inr ⟨base12_36,init12_36⟩
def base12_37 : Nat := baseWord 12 37
theorem init12_37 : initialOK (boxAt 12 37) (cachedGrid 12 37) base12_37 = true ∧
    basicTree 12 37 base12_37 = true := by
  have h : (initialOK (boxAt 12 37) (cachedGrid 12 37) base12_37 &&
      basicTree 12 37 base12_37) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_37 : Prepared 12 37 := Or.inr ⟨base12_37,init12_37⟩
def base12_38 : Nat := baseWord 12 38
theorem init12_38 : initialOK (boxAt 12 38) (cachedGrid 12 38) base12_38 = true ∧
    basicTree 12 38 base12_38 = true := by
  have h : (initialOK (boxAt 12 38) (cachedGrid 12 38) base12_38 &&
      basicTree 12 38 base12_38) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_38 : Prepared 12 38 := Or.inr ⟨base12_38,init12_38⟩
def base12_39 : Nat := baseWord 12 39
theorem init12_39 : initialOK (boxAt 12 39) (cachedGrid 12 39) base12_39 = true ∧
    basicTree 12 39 base12_39 = true := by
  have h : (initialOK (boxAt 12 39) (cachedGrid 12 39) base12_39 &&
      basicTree 12 39 base12_39) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_39 : Prepared 12 39 := Or.inr ⟨base12_39,init12_39⟩
def base12_40 : Nat := baseWord 12 40
theorem init12_40 : initialOK (boxAt 12 40) (cachedGrid 12 40) base12_40 = true ∧
    basicTree 12 40 base12_40 = true := by
  have h : (initialOK (boxAt 12 40) (cachedGrid 12 40) base12_40 &&
      basicTree 12 40 base12_40) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_40 : Prepared 12 40 := Or.inr ⟨base12_40,init12_40⟩
def base12_41 : Nat := baseWord 12 41
theorem init12_41 : initialOK (boxAt 12 41) (cachedGrid 12 41) base12_41 = true ∧
    basicTree 12 41 base12_41 = true := by
  have h : (initialOK (boxAt 12 41) (cachedGrid 12 41) base12_41 &&
      basicTree 12 41 base12_41) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_41 : Prepared 12 41 := Or.inr ⟨base12_41,init12_41⟩
def base12_42 : Nat := baseWord 12 42
theorem init12_42 : initialOK (boxAt 12 42) (cachedGrid 12 42) base12_42 = true ∧
    basicTree 12 42 base12_42 = true := by
  have h : (initialOK (boxAt 12 42) (cachedGrid 12 42) base12_42 &&
      basicTree 12 42 base12_42) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_42 : Prepared 12 42 := Or.inr ⟨base12_42,init12_42⟩
def base12_43 : Nat := baseWord 12 43
theorem init12_43 : initialOK (boxAt 12 43) (cachedGrid 12 43) base12_43 = true ∧
    basicTree 12 43 base12_43 = true := by
  have h : (initialOK (boxAt 12 43) (cachedGrid 12 43) base12_43 &&
      basicTree 12 43 base12_43) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_43 : Prepared 12 43 := Or.inr ⟨base12_43,init12_43⟩
def base12_44 : Nat := baseWord 12 44
theorem init12_44 : initialOK (boxAt 12 44) (cachedGrid 12 44) base12_44 = true ∧
    basicTree 12 44 base12_44 = true := by
  have h : (initialOK (boxAt 12 44) (cachedGrid 12 44) base12_44 &&
      basicTree 12 44 base12_44) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_44 : Prepared 12 44 := Or.inr ⟨base12_44,init12_44⟩
def base12_45 : Nat := baseWord 12 45
theorem init12_45 : initialOK (boxAt 12 45) (cachedGrid 12 45) base12_45 = true ∧
    basicTree 12 45 base12_45 = true := by
  have h : (initialOK (boxAt 12 45) (cachedGrid 12 45) base12_45 &&
      basicTree 12 45 base12_45) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_45 : Prepared 12 45 := Or.inr ⟨base12_45,init12_45⟩
def base12_46 : Nat := baseWord 12 46
theorem init12_46 : initialOK (boxAt 12 46) (cachedGrid 12 46) base12_46 = true ∧
    basicTree 12 46 base12_46 = true := by
  have h : (initialOK (boxAt 12 46) (cachedGrid 12 46) base12_46 &&
      basicTree 12 46 base12_46) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_46 : Prepared 12 46 := Or.inr ⟨base12_46,init12_46⟩
def base12_47 : Nat := baseWord 12 47
theorem init12_47 : initialOK (boxAt 12 47) (cachedGrid 12 47) base12_47 = true ∧
    basicTree 12 47 base12_47 = true := by
  have h : (initialOK (boxAt 12 47) (cachedGrid 12 47) base12_47 &&
      basicTree 12 47 base12_47) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_47 : Prepared 12 47 := Or.inr ⟨base12_47,init12_47⟩

end Stage8Universal.D512
