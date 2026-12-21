import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base26_32 : Nat := baseWord 26 32
theorem init26_32 : initialOK (boxAt 26 32) (cachedGrid 26 32) base26_32 = true ∧
    basicTree 26 32 base26_32 = true := by
  have h : (initialOK (boxAt 26 32) (cachedGrid 26 32) base26_32 &&
      basicTree 26 32 base26_32) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_32 : Prepared 26 32 := Or.inr ⟨base26_32,init26_32⟩
def base26_33 : Nat := baseWord 26 33
theorem init26_33 : initialOK (boxAt 26 33) (cachedGrid 26 33) base26_33 = true ∧
    basicTree 26 33 base26_33 = true := by
  have h : (initialOK (boxAt 26 33) (cachedGrid 26 33) base26_33 &&
      basicTree 26 33 base26_33) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_33 : Prepared 26 33 := Or.inr ⟨base26_33,init26_33⟩
def base26_34 : Nat := baseWord 26 34
theorem init26_34 : initialOK (boxAt 26 34) (cachedGrid 26 34) base26_34 = true ∧
    basicTree 26 34 base26_34 = true := by
  have h : (initialOK (boxAt 26 34) (cachedGrid 26 34) base26_34 &&
      basicTree 26 34 base26_34) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_34 : Prepared 26 34 := Or.inr ⟨base26_34,init26_34⟩
def base26_35 : Nat := baseWord 26 35
theorem init26_35 : initialOK (boxAt 26 35) (cachedGrid 26 35) base26_35 = true ∧
    basicTree 26 35 base26_35 = true := by
  have h : (initialOK (boxAt 26 35) (cachedGrid 26 35) base26_35 &&
      basicTree 26 35 base26_35) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_35 : Prepared 26 35 := Or.inr ⟨base26_35,init26_35⟩
def base26_36 : Nat := baseWord 26 36
theorem init26_36 : initialOK (boxAt 26 36) (cachedGrid 26 36) base26_36 = true ∧
    basicTree 26 36 base26_36 = true := by
  have h : (initialOK (boxAt 26 36) (cachedGrid 26 36) base26_36 &&
      basicTree 26 36 base26_36) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_36 : Prepared 26 36 := Or.inr ⟨base26_36,init26_36⟩
def base26_37 : Nat := baseWord 26 37
theorem init26_37 : initialOK (boxAt 26 37) (cachedGrid 26 37) base26_37 = true ∧
    basicTree 26 37 base26_37 = true := by
  have h : (initialOK (boxAt 26 37) (cachedGrid 26 37) base26_37 &&
      basicTree 26 37 base26_37) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_37 : Prepared 26 37 := Or.inr ⟨base26_37,init26_37⟩
def base26_38 : Nat := baseWord 26 38
theorem init26_38 : initialOK (boxAt 26 38) (cachedGrid 26 38) base26_38 = true ∧
    basicTree 26 38 base26_38 = true := by
  have h : (initialOK (boxAt 26 38) (cachedGrid 26 38) base26_38 &&
      basicTree 26 38 base26_38) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_38 : Prepared 26 38 := Or.inr ⟨base26_38,init26_38⟩
def base26_39 : Nat := baseWord 26 39
theorem init26_39 : initialOK (boxAt 26 39) (cachedGrid 26 39) base26_39 = true ∧
    basicTree 26 39 base26_39 = true := by
  have h : (initialOK (boxAt 26 39) (cachedGrid 26 39) base26_39 &&
      basicTree 26 39 base26_39) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_39 : Prepared 26 39 := Or.inr ⟨base26_39,init26_39⟩
def base26_40 : Nat := baseWord 26 40
theorem init26_40 : initialOK (boxAt 26 40) (cachedGrid 26 40) base26_40 = true ∧
    basicTree 26 40 base26_40 = true := by
  have h : (initialOK (boxAt 26 40) (cachedGrid 26 40) base26_40 &&
      basicTree 26 40 base26_40) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_40 : Prepared 26 40 := Or.inr ⟨base26_40,init26_40⟩
def base26_41 : Nat := baseWord 26 41
theorem init26_41 : initialOK (boxAt 26 41) (cachedGrid 26 41) base26_41 = true ∧
    basicTree 26 41 base26_41 = true := by
  have h : (initialOK (boxAt 26 41) (cachedGrid 26 41) base26_41 &&
      basicTree 26 41 base26_41) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_41 : Prepared 26 41 := Or.inr ⟨base26_41,init26_41⟩
def base26_42 : Nat := baseWord 26 42
theorem init26_42 : initialOK (boxAt 26 42) (cachedGrid 26 42) base26_42 = true ∧
    basicTree 26 42 base26_42 = true := by
  have h : (initialOK (boxAt 26 42) (cachedGrid 26 42) base26_42 &&
      basicTree 26 42 base26_42) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_42 : Prepared 26 42 := Or.inr ⟨base26_42,init26_42⟩
def base26_43 : Nat := baseWord 26 43
theorem init26_43 : initialOK (boxAt 26 43) (cachedGrid 26 43) base26_43 = true ∧
    basicTree 26 43 base26_43 = true := by
  have h : (initialOK (boxAt 26 43) (cachedGrid 26 43) base26_43 &&
      basicTree 26 43 base26_43) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_43 : Prepared 26 43 := Or.inr ⟨base26_43,init26_43⟩
def base26_44 : Nat := baseWord 26 44
theorem init26_44 : initialOK (boxAt 26 44) (cachedGrid 26 44) base26_44 = true ∧
    basicTree 26 44 base26_44 = true := by
  have h : (initialOK (boxAt 26 44) (cachedGrid 26 44) base26_44 &&
      basicTree 26 44 base26_44) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_44 : Prepared 26 44 := Or.inr ⟨base26_44,init26_44⟩
def base26_45 : Nat := baseWord 26 45
theorem init26_45 : initialOK (boxAt 26 45) (cachedGrid 26 45) base26_45 = true ∧
    basicTree 26 45 base26_45 = true := by
  have h : (initialOK (boxAt 26 45) (cachedGrid 26 45) base26_45 &&
      basicTree 26 45 base26_45) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_45 : Prepared 26 45 := Or.inr ⟨base26_45,init26_45⟩
def base26_46 : Nat := baseWord 26 46
theorem init26_46 : initialOK (boxAt 26 46) (cachedGrid 26 46) base26_46 = true ∧
    basicTree 26 46 base26_46 = true := by
  have h : (initialOK (boxAt 26 46) (cachedGrid 26 46) base26_46 &&
      basicTree 26 46 base26_46) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_46 : Prepared 26 46 := Or.inr ⟨base26_46,init26_46⟩
def base26_47 : Nat := baseWord 26 47
theorem init26_47 : initialOK (boxAt 26 47) (cachedGrid 26 47) base26_47 = true ∧
    basicTree 26 47 base26_47 = true := by
  have h : (initialOK (boxAt 26 47) (cachedGrid 26 47) base26_47 &&
      basicTree 26 47 base26_47) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_47 : Prepared 26 47 := Or.inr ⟨base26_47,init26_47⟩

end Stage8Universal.D512
