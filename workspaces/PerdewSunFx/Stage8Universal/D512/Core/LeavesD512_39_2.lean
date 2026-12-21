import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base39_32 : Nat := baseWord 39 32
theorem init39_32 : initialOK (boxAt 39 32) (cachedGrid 39 32) base39_32 = true ∧
    basicTree 39 32 base39_32 = true := by
  have h : (initialOK (boxAt 39 32) (cachedGrid 39 32) base39_32 &&
      basicTree 39 32 base39_32) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_32 : Prepared 39 32 := Or.inr ⟨base39_32,init39_32⟩
def base39_33 : Nat := baseWord 39 33
theorem init39_33 : initialOK (boxAt 39 33) (cachedGrid 39 33) base39_33 = true ∧
    basicTree 39 33 base39_33 = true := by
  have h : (initialOK (boxAt 39 33) (cachedGrid 39 33) base39_33 &&
      basicTree 39 33 base39_33) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_33 : Prepared 39 33 := Or.inr ⟨base39_33,init39_33⟩
def base39_34 : Nat := baseWord 39 34
theorem init39_34 : initialOK (boxAt 39 34) (cachedGrid 39 34) base39_34 = true ∧
    basicTree 39 34 base39_34 = true := by
  have h : (initialOK (boxAt 39 34) (cachedGrid 39 34) base39_34 &&
      basicTree 39 34 base39_34) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_34 : Prepared 39 34 := Or.inr ⟨base39_34,init39_34⟩
def base39_35 : Nat := baseWord 39 35
theorem init39_35 : initialOK (boxAt 39 35) (cachedGrid 39 35) base39_35 = true ∧
    basicTree 39 35 base39_35 = true := by
  have h : (initialOK (boxAt 39 35) (cachedGrid 39 35) base39_35 &&
      basicTree 39 35 base39_35) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_35 : Prepared 39 35 := Or.inr ⟨base39_35,init39_35⟩
def base39_36 : Nat := baseWord 39 36
theorem init39_36 : initialOK (boxAt 39 36) (cachedGrid 39 36) base39_36 = true ∧
    basicTree 39 36 base39_36 = true := by
  have h : (initialOK (boxAt 39 36) (cachedGrid 39 36) base39_36 &&
      basicTree 39 36 base39_36) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_36 : Prepared 39 36 := Or.inr ⟨base39_36,init39_36⟩
def base39_37 : Nat := baseWord 39 37
theorem init39_37 : initialOK (boxAt 39 37) (cachedGrid 39 37) base39_37 = true ∧
    basicTree 39 37 base39_37 = true := by
  have h : (initialOK (boxAt 39 37) (cachedGrid 39 37) base39_37 &&
      basicTree 39 37 base39_37) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_37 : Prepared 39 37 := Or.inr ⟨base39_37,init39_37⟩
def base39_38 : Nat := baseWord 39 38
theorem init39_38 : initialOK (boxAt 39 38) (cachedGrid 39 38) base39_38 = true ∧
    basicTree 39 38 base39_38 = true := by
  have h : (initialOK (boxAt 39 38) (cachedGrid 39 38) base39_38 &&
      basicTree 39 38 base39_38) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_38 : Prepared 39 38 := Or.inr ⟨base39_38,init39_38⟩
def base39_39 : Nat := baseWord 39 39
theorem init39_39 : initialOK (boxAt 39 39) (cachedGrid 39 39) base39_39 = true ∧
    basicTree 39 39 base39_39 = true := by
  have h : (initialOK (boxAt 39 39) (cachedGrid 39 39) base39_39 &&
      basicTree 39 39 base39_39) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_39 : Prepared 39 39 := Or.inr ⟨base39_39,init39_39⟩
def base39_40 : Nat := baseWord 39 40
theorem init39_40 : initialOK (boxAt 39 40) (cachedGrid 39 40) base39_40 = true ∧
    basicTree 39 40 base39_40 = true := by
  have h : (initialOK (boxAt 39 40) (cachedGrid 39 40) base39_40 &&
      basicTree 39 40 base39_40) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_40 : Prepared 39 40 := Or.inr ⟨base39_40,init39_40⟩
def base39_41 : Nat := baseWord 39 41
theorem init39_41 : initialOK (boxAt 39 41) (cachedGrid 39 41) base39_41 = true ∧
    basicTree 39 41 base39_41 = true := by
  have h : (initialOK (boxAt 39 41) (cachedGrid 39 41) base39_41 &&
      basicTree 39 41 base39_41) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_41 : Prepared 39 41 := Or.inr ⟨base39_41,init39_41⟩
def base39_42 : Nat := baseWord 39 42
theorem init39_42 : initialOK (boxAt 39 42) (cachedGrid 39 42) base39_42 = true ∧
    basicTree 39 42 base39_42 = true := by
  have h : (initialOK (boxAt 39 42) (cachedGrid 39 42) base39_42 &&
      basicTree 39 42 base39_42) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_42 : Prepared 39 42 := Or.inr ⟨base39_42,init39_42⟩
def base39_43 : Nat := baseWord 39 43
theorem init39_43 : initialOK (boxAt 39 43) (cachedGrid 39 43) base39_43 = true ∧
    basicTree 39 43 base39_43 = true := by
  have h : (initialOK (boxAt 39 43) (cachedGrid 39 43) base39_43 &&
      basicTree 39 43 base39_43) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_43 : Prepared 39 43 := Or.inr ⟨base39_43,init39_43⟩
def base39_44 : Nat := baseWord 39 44
theorem init39_44 : initialOK (boxAt 39 44) (cachedGrid 39 44) base39_44 = true ∧
    basicTree 39 44 base39_44 = true := by
  have h : (initialOK (boxAt 39 44) (cachedGrid 39 44) base39_44 &&
      basicTree 39 44 base39_44) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_44 : Prepared 39 44 := Or.inr ⟨base39_44,init39_44⟩
def base39_45 : Nat := baseWord 39 45
theorem init39_45 : initialOK (boxAt 39 45) (cachedGrid 39 45) base39_45 = true ∧
    basicTree 39 45 base39_45 = true := by
  have h : (initialOK (boxAt 39 45) (cachedGrid 39 45) base39_45 &&
      basicTree 39 45 base39_45) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_45 : Prepared 39 45 := Or.inr ⟨base39_45,init39_45⟩
def base39_46 : Nat := baseWord 39 46
theorem init39_46 : initialOK (boxAt 39 46) (cachedGrid 39 46) base39_46 = true ∧
    basicTree 39 46 base39_46 = true := by
  have h : (initialOK (boxAt 39 46) (cachedGrid 39 46) base39_46 &&
      basicTree 39 46 base39_46) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_46 : Prepared 39 46 := Or.inr ⟨base39_46,init39_46⟩
def base39_47 : Nat := baseWord 39 47
theorem init39_47 : initialOK (boxAt 39 47) (cachedGrid 39 47) base39_47 = true ∧
    basicTree 39 47 base39_47 = true := by
  have h : (initialOK (boxAt 39 47) (cachedGrid 39 47) base39_47 &&
      basicTree 39 47 base39_47) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_47 : Prepared 39 47 := Or.inr ⟨base39_47,init39_47⟩

end Stage8Universal.D512
