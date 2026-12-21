import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base55_32 : Nat := baseWord 55 32
theorem init55_32 : initialOK (boxAt 55 32) (cachedGrid 55 32) base55_32 = true ∧
    basicTree 55 32 base55_32 = true := by
  have h : (initialOK (boxAt 55 32) (cachedGrid 55 32) base55_32 &&
      basicTree 55 32 base55_32) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_32 : Prepared 55 32 := Or.inr ⟨base55_32,init55_32⟩
def base55_33 : Nat := baseWord 55 33
theorem init55_33 : initialOK (boxAt 55 33) (cachedGrid 55 33) base55_33 = true ∧
    basicTree 55 33 base55_33 = true := by
  have h : (initialOK (boxAt 55 33) (cachedGrid 55 33) base55_33 &&
      basicTree 55 33 base55_33) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_33 : Prepared 55 33 := Or.inr ⟨base55_33,init55_33⟩
def base55_34 : Nat := baseWord 55 34
theorem init55_34 : initialOK (boxAt 55 34) (cachedGrid 55 34) base55_34 = true ∧
    basicTree 55 34 base55_34 = true := by
  have h : (initialOK (boxAt 55 34) (cachedGrid 55 34) base55_34 &&
      basicTree 55 34 base55_34) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_34 : Prepared 55 34 := Or.inr ⟨base55_34,init55_34⟩
def base55_35 : Nat := baseWord 55 35
theorem init55_35 : initialOK (boxAt 55 35) (cachedGrid 55 35) base55_35 = true ∧
    basicTree 55 35 base55_35 = true := by
  have h : (initialOK (boxAt 55 35) (cachedGrid 55 35) base55_35 &&
      basicTree 55 35 base55_35) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_35 : Prepared 55 35 := Or.inr ⟨base55_35,init55_35⟩
def base55_36 : Nat := baseWord 55 36
theorem init55_36 : initialOK (boxAt 55 36) (cachedGrid 55 36) base55_36 = true ∧
    basicTree 55 36 base55_36 = true := by
  have h : (initialOK (boxAt 55 36) (cachedGrid 55 36) base55_36 &&
      basicTree 55 36 base55_36) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_36 : Prepared 55 36 := Or.inr ⟨base55_36,init55_36⟩
def base55_37 : Nat := baseWord 55 37
theorem init55_37 : initialOK (boxAt 55 37) (cachedGrid 55 37) base55_37 = true ∧
    basicTree 55 37 base55_37 = true := by
  have h : (initialOK (boxAt 55 37) (cachedGrid 55 37) base55_37 &&
      basicTree 55 37 base55_37) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_37 : Prepared 55 37 := Or.inr ⟨base55_37,init55_37⟩
def base55_38 : Nat := baseWord 55 38
theorem init55_38 : initialOK (boxAt 55 38) (cachedGrid 55 38) base55_38 = true ∧
    basicTree 55 38 base55_38 = true := by
  have h : (initialOK (boxAt 55 38) (cachedGrid 55 38) base55_38 &&
      basicTree 55 38 base55_38) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_38 : Prepared 55 38 := Or.inr ⟨base55_38,init55_38⟩
def base55_39 : Nat := baseWord 55 39
theorem init55_39 : initialOK (boxAt 55 39) (cachedGrid 55 39) base55_39 = true ∧
    basicTree 55 39 base55_39 = true := by
  have h : (initialOK (boxAt 55 39) (cachedGrid 55 39) base55_39 &&
      basicTree 55 39 base55_39) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_39 : Prepared 55 39 := Or.inr ⟨base55_39,init55_39⟩
def base55_40 : Nat := baseWord 55 40
theorem init55_40 : initialOK (boxAt 55 40) (cachedGrid 55 40) base55_40 = true ∧
    basicTree 55 40 base55_40 = true := by
  have h : (initialOK (boxAt 55 40) (cachedGrid 55 40) base55_40 &&
      basicTree 55 40 base55_40) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_40 : Prepared 55 40 := Or.inr ⟨base55_40,init55_40⟩
def base55_41 : Nat := baseWord 55 41
theorem init55_41 : initialOK (boxAt 55 41) (cachedGrid 55 41) base55_41 = true ∧
    basicTree 55 41 base55_41 = true := by
  have h : (initialOK (boxAt 55 41) (cachedGrid 55 41) base55_41 &&
      basicTree 55 41 base55_41) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_41 : Prepared 55 41 := Or.inr ⟨base55_41,init55_41⟩
def base55_42 : Nat := baseWord 55 42
theorem init55_42 : initialOK (boxAt 55 42) (cachedGrid 55 42) base55_42 = true ∧
    basicTree 55 42 base55_42 = true := by
  have h : (initialOK (boxAt 55 42) (cachedGrid 55 42) base55_42 &&
      basicTree 55 42 base55_42) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_42 : Prepared 55 42 := Or.inr ⟨base55_42,init55_42⟩
def base55_43 : Nat := baseWord 55 43
theorem init55_43 : initialOK (boxAt 55 43) (cachedGrid 55 43) base55_43 = true ∧
    basicTree 55 43 base55_43 = true := by
  have h : (initialOK (boxAt 55 43) (cachedGrid 55 43) base55_43 &&
      basicTree 55 43 base55_43) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_43 : Prepared 55 43 := Or.inr ⟨base55_43,init55_43⟩
def base55_44 : Nat := baseWord 55 44
theorem init55_44 : initialOK (boxAt 55 44) (cachedGrid 55 44) base55_44 = true ∧
    basicTree 55 44 base55_44 = true := by
  have h : (initialOK (boxAt 55 44) (cachedGrid 55 44) base55_44 &&
      basicTree 55 44 base55_44) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_44 : Prepared 55 44 := Or.inr ⟨base55_44,init55_44⟩
def base55_45 : Nat := baseWord 55 45
theorem init55_45 : initialOK (boxAt 55 45) (cachedGrid 55 45) base55_45 = true ∧
    basicTree 55 45 base55_45 = true := by
  have h : (initialOK (boxAt 55 45) (cachedGrid 55 45) base55_45 &&
      basicTree 55 45 base55_45) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_45 : Prepared 55 45 := Or.inr ⟨base55_45,init55_45⟩
def base55_46 : Nat := baseWord 55 46
theorem init55_46 : initialOK (boxAt 55 46) (cachedGrid 55 46) base55_46 = true ∧
    basicTree 55 46 base55_46 = true := by
  have h : (initialOK (boxAt 55 46) (cachedGrid 55 46) base55_46 &&
      basicTree 55 46 base55_46) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_46 : Prepared 55 46 := Or.inr ⟨base55_46,init55_46⟩
def base55_47 : Nat := baseWord 55 47
theorem init55_47 : initialOK (boxAt 55 47) (cachedGrid 55 47) base55_47 = true ∧
    basicTree 55 47 base55_47 = true := by
  have h : (initialOK (boxAt 55 47) (cachedGrid 55 47) base55_47 &&
      basicTree 55 47 base55_47) = true := by
    rw [basicTree, treeAt_row 55 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep55_47 : Prepared 55 47 := Or.inr ⟨base55_47,init55_47⟩

end Stage8Universal.D512
