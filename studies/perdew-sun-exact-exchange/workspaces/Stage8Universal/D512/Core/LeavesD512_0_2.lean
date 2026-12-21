import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_32 : Nat := baseWord 0 32
theorem init0_32 : initialOK (boxAt 0 32) (cachedGrid 0 32) base0_32 = true ∧
    basicTree 0 32 base0_32 = true := by
  have h : (initialOK (boxAt 0 32) (cachedGrid 0 32) base0_32 &&
      basicTree 0 32 base0_32) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_32 : Prepared 0 32 := Or.inr ⟨base0_32,init0_32⟩
def base0_33 : Nat := baseWord 0 33
theorem init0_33 : initialOK (boxAt 0 33) (cachedGrid 0 33) base0_33 = true ∧
    basicTree 0 33 base0_33 = true := by
  have h : (initialOK (boxAt 0 33) (cachedGrid 0 33) base0_33 &&
      basicTree 0 33 base0_33) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_33 : Prepared 0 33 := Or.inr ⟨base0_33,init0_33⟩
def base0_34 : Nat := baseWord 0 34
theorem init0_34 : initialOK (boxAt 0 34) (cachedGrid 0 34) base0_34 = true ∧
    basicTree 0 34 base0_34 = true := by
  have h : (initialOK (boxAt 0 34) (cachedGrid 0 34) base0_34 &&
      basicTree 0 34 base0_34) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_34 : Prepared 0 34 := Or.inr ⟨base0_34,init0_34⟩
def base0_35 : Nat := baseWord 0 35
theorem init0_35 : initialOK (boxAt 0 35) (cachedGrid 0 35) base0_35 = true ∧
    basicTree 0 35 base0_35 = true := by
  have h : (initialOK (boxAt 0 35) (cachedGrid 0 35) base0_35 &&
      basicTree 0 35 base0_35) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_35 : Prepared 0 35 := Or.inr ⟨base0_35,init0_35⟩
def base0_36 : Nat := baseWord 0 36
theorem init0_36 : initialOK (boxAt 0 36) (cachedGrid 0 36) base0_36 = true ∧
    basicTree 0 36 base0_36 = true := by
  have h : (initialOK (boxAt 0 36) (cachedGrid 0 36) base0_36 &&
      basicTree 0 36 base0_36) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_36 : Prepared 0 36 := Or.inr ⟨base0_36,init0_36⟩
def base0_37 : Nat := baseWord 0 37
theorem init0_37 : initialOK (boxAt 0 37) (cachedGrid 0 37) base0_37 = true ∧
    basicTree 0 37 base0_37 = true := by
  have h : (initialOK (boxAt 0 37) (cachedGrid 0 37) base0_37 &&
      basicTree 0 37 base0_37) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_37 : Prepared 0 37 := Or.inr ⟨base0_37,init0_37⟩
def base0_38 : Nat := baseWord 0 38
theorem init0_38 : initialOK (boxAt 0 38) (cachedGrid 0 38) base0_38 = true ∧
    basicTree 0 38 base0_38 = true := by
  have h : (initialOK (boxAt 0 38) (cachedGrid 0 38) base0_38 &&
      basicTree 0 38 base0_38) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_38 : Prepared 0 38 := Or.inr ⟨base0_38,init0_38⟩
def base0_39 : Nat := baseWord 0 39
theorem init0_39 : initialOK (boxAt 0 39) (cachedGrid 0 39) base0_39 = true ∧
    basicTree 0 39 base0_39 = true := by
  have h : (initialOK (boxAt 0 39) (cachedGrid 0 39) base0_39 &&
      basicTree 0 39 base0_39) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_39 : Prepared 0 39 := Or.inr ⟨base0_39,init0_39⟩
def base0_40 : Nat := baseWord 0 40
theorem init0_40 : initialOK (boxAt 0 40) (cachedGrid 0 40) base0_40 = true ∧
    basicTree 0 40 base0_40 = true := by
  have h : (initialOK (boxAt 0 40) (cachedGrid 0 40) base0_40 &&
      basicTree 0 40 base0_40) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_40 : Prepared 0 40 := Or.inr ⟨base0_40,init0_40⟩
def base0_41 : Nat := baseWord 0 41
theorem init0_41 : initialOK (boxAt 0 41) (cachedGrid 0 41) base0_41 = true ∧
    basicTree 0 41 base0_41 = true := by
  have h : (initialOK (boxAt 0 41) (cachedGrid 0 41) base0_41 &&
      basicTree 0 41 base0_41) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_41 : Prepared 0 41 := Or.inr ⟨base0_41,init0_41⟩
def base0_42 : Nat := baseWord 0 42
theorem init0_42 : initialOK (boxAt 0 42) (cachedGrid 0 42) base0_42 = true ∧
    basicTree 0 42 base0_42 = true := by
  have h : (initialOK (boxAt 0 42) (cachedGrid 0 42) base0_42 &&
      basicTree 0 42 base0_42) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_42 : Prepared 0 42 := Or.inr ⟨base0_42,init0_42⟩
def base0_43 : Nat := baseWord 0 43
theorem init0_43 : initialOK (boxAt 0 43) (cachedGrid 0 43) base0_43 = true ∧
    basicTree 0 43 base0_43 = true := by
  have h : (initialOK (boxAt 0 43) (cachedGrid 0 43) base0_43 &&
      basicTree 0 43 base0_43) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_43 : Prepared 0 43 := Or.inr ⟨base0_43,init0_43⟩
def base0_44 : Nat := baseWord 0 44
theorem init0_44 : initialOK (boxAt 0 44) (cachedGrid 0 44) base0_44 = true ∧
    basicTree 0 44 base0_44 = true := by
  have h : (initialOK (boxAt 0 44) (cachedGrid 0 44) base0_44 &&
      basicTree 0 44 base0_44) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_44 : Prepared 0 44 := Or.inr ⟨base0_44,init0_44⟩
def base0_45 : Nat := baseWord 0 45
theorem init0_45 : initialOK (boxAt 0 45) (cachedGrid 0 45) base0_45 = true ∧
    basicTree 0 45 base0_45 = true := by
  have h : (initialOK (boxAt 0 45) (cachedGrid 0 45) base0_45 &&
      basicTree 0 45 base0_45) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_45 : Prepared 0 45 := Or.inr ⟨base0_45,init0_45⟩
def base0_46 : Nat := baseWord 0 46
theorem init0_46 : initialOK (boxAt 0 46) (cachedGrid 0 46) base0_46 = true ∧
    basicTree 0 46 base0_46 = true := by
  have h : (initialOK (boxAt 0 46) (cachedGrid 0 46) base0_46 &&
      basicTree 0 46 base0_46) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_46 : Prepared 0 46 := Or.inr ⟨base0_46,init0_46⟩
def base0_47 : Nat := baseWord 0 47
theorem init0_47 : initialOK (boxAt 0 47) (cachedGrid 0 47) base0_47 = true ∧
    basicTree 0 47 base0_47 = true := by
  have h : (initialOK (boxAt 0 47) (cachedGrid 0 47) base0_47 &&
      basicTree 0 47 base0_47) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_47 : Prepared 0 47 := Or.inr ⟨base0_47,init0_47⟩

end Stage8Universal.D512
