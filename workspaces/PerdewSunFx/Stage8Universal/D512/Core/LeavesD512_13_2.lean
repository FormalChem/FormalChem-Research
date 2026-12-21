import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base13_32 : Nat := baseWord 13 32
theorem init13_32 : initialOK (boxAt 13 32) (cachedGrid 13 32) base13_32 = true ∧
    basicTree 13 32 base13_32 = true := by
  have h : (initialOK (boxAt 13 32) (cachedGrid 13 32) base13_32 &&
      basicTree 13 32 base13_32) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_32 : Prepared 13 32 := Or.inr ⟨base13_32,init13_32⟩
def base13_33 : Nat := baseWord 13 33
theorem init13_33 : initialOK (boxAt 13 33) (cachedGrid 13 33) base13_33 = true ∧
    basicTree 13 33 base13_33 = true := by
  have h : (initialOK (boxAt 13 33) (cachedGrid 13 33) base13_33 &&
      basicTree 13 33 base13_33) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_33 : Prepared 13 33 := Or.inr ⟨base13_33,init13_33⟩
def base13_34 : Nat := baseWord 13 34
theorem init13_34 : initialOK (boxAt 13 34) (cachedGrid 13 34) base13_34 = true ∧
    basicTree 13 34 base13_34 = true := by
  have h : (initialOK (boxAt 13 34) (cachedGrid 13 34) base13_34 &&
      basicTree 13 34 base13_34) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_34 : Prepared 13 34 := Or.inr ⟨base13_34,init13_34⟩
def base13_35 : Nat := baseWord 13 35
theorem init13_35 : initialOK (boxAt 13 35) (cachedGrid 13 35) base13_35 = true ∧
    basicTree 13 35 base13_35 = true := by
  have h : (initialOK (boxAt 13 35) (cachedGrid 13 35) base13_35 &&
      basicTree 13 35 base13_35) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_35 : Prepared 13 35 := Or.inr ⟨base13_35,init13_35⟩
def base13_36 : Nat := baseWord 13 36
theorem init13_36 : initialOK (boxAt 13 36) (cachedGrid 13 36) base13_36 = true ∧
    basicTree 13 36 base13_36 = true := by
  have h : (initialOK (boxAt 13 36) (cachedGrid 13 36) base13_36 &&
      basicTree 13 36 base13_36) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_36 : Prepared 13 36 := Or.inr ⟨base13_36,init13_36⟩
def base13_37 : Nat := baseWord 13 37
theorem init13_37 : initialOK (boxAt 13 37) (cachedGrid 13 37) base13_37 = true ∧
    basicTree 13 37 base13_37 = true := by
  have h : (initialOK (boxAt 13 37) (cachedGrid 13 37) base13_37 &&
      basicTree 13 37 base13_37) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_37 : Prepared 13 37 := Or.inr ⟨base13_37,init13_37⟩
def base13_38 : Nat := baseWord 13 38
theorem init13_38 : initialOK (boxAt 13 38) (cachedGrid 13 38) base13_38 = true ∧
    basicTree 13 38 base13_38 = true := by
  have h : (initialOK (boxAt 13 38) (cachedGrid 13 38) base13_38 &&
      basicTree 13 38 base13_38) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_38 : Prepared 13 38 := Or.inr ⟨base13_38,init13_38⟩
def base13_39 : Nat := baseWord 13 39
theorem init13_39 : initialOK (boxAt 13 39) (cachedGrid 13 39) base13_39 = true ∧
    basicTree 13 39 base13_39 = true := by
  have h : (initialOK (boxAt 13 39) (cachedGrid 13 39) base13_39 &&
      basicTree 13 39 base13_39) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_39 : Prepared 13 39 := Or.inr ⟨base13_39,init13_39⟩
def base13_40 : Nat := baseWord 13 40
theorem init13_40 : initialOK (boxAt 13 40) (cachedGrid 13 40) base13_40 = true ∧
    basicTree 13 40 base13_40 = true := by
  have h : (initialOK (boxAt 13 40) (cachedGrid 13 40) base13_40 &&
      basicTree 13 40 base13_40) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_40 : Prepared 13 40 := Or.inr ⟨base13_40,init13_40⟩
def base13_41 : Nat := baseWord 13 41
theorem init13_41 : initialOK (boxAt 13 41) (cachedGrid 13 41) base13_41 = true ∧
    basicTree 13 41 base13_41 = true := by
  have h : (initialOK (boxAt 13 41) (cachedGrid 13 41) base13_41 &&
      basicTree 13 41 base13_41) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_41 : Prepared 13 41 := Or.inr ⟨base13_41,init13_41⟩
def base13_42 : Nat := baseWord 13 42
theorem init13_42 : initialOK (boxAt 13 42) (cachedGrid 13 42) base13_42 = true ∧
    basicTree 13 42 base13_42 = true := by
  have h : (initialOK (boxAt 13 42) (cachedGrid 13 42) base13_42 &&
      basicTree 13 42 base13_42) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_42 : Prepared 13 42 := Or.inr ⟨base13_42,init13_42⟩
def base13_43 : Nat := baseWord 13 43
theorem init13_43 : initialOK (boxAt 13 43) (cachedGrid 13 43) base13_43 = true ∧
    basicTree 13 43 base13_43 = true := by
  have h : (initialOK (boxAt 13 43) (cachedGrid 13 43) base13_43 &&
      basicTree 13 43 base13_43) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_43 : Prepared 13 43 := Or.inr ⟨base13_43,init13_43⟩
def base13_44 : Nat := baseWord 13 44
theorem init13_44 : initialOK (boxAt 13 44) (cachedGrid 13 44) base13_44 = true ∧
    basicTree 13 44 base13_44 = true := by
  have h : (initialOK (boxAt 13 44) (cachedGrid 13 44) base13_44 &&
      basicTree 13 44 base13_44) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_44 : Prepared 13 44 := Or.inr ⟨base13_44,init13_44⟩
def base13_45 : Nat := baseWord 13 45
theorem init13_45 : initialOK (boxAt 13 45) (cachedGrid 13 45) base13_45 = true ∧
    basicTree 13 45 base13_45 = true := by
  have h : (initialOK (boxAt 13 45) (cachedGrid 13 45) base13_45 &&
      basicTree 13 45 base13_45) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_45 : Prepared 13 45 := Or.inr ⟨base13_45,init13_45⟩
def base13_46 : Nat := baseWord 13 46
theorem init13_46 : initialOK (boxAt 13 46) (cachedGrid 13 46) base13_46 = true ∧
    basicTree 13 46 base13_46 = true := by
  have h : (initialOK (boxAt 13 46) (cachedGrid 13 46) base13_46 &&
      basicTree 13 46 base13_46) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_46 : Prepared 13 46 := Or.inr ⟨base13_46,init13_46⟩
def base13_47 : Nat := baseWord 13 47
theorem init13_47 : initialOK (boxAt 13 47) (cachedGrid 13 47) base13_47 = true ∧
    basicTree 13 47 base13_47 = true := by
  have h : (initialOK (boxAt 13 47) (cachedGrid 13 47) base13_47 &&
      basicTree 13 47 base13_47) = true := by
    rw [basicTree, treeAt_row 13 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep13_47 : Prepared 13 47 := Or.inr ⟨base13_47,init13_47⟩

end Stage8Universal.D512
