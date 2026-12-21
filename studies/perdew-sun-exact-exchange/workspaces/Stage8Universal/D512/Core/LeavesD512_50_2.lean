import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base50_32 : Nat := baseWord 50 32
theorem init50_32 : initialOK (boxAt 50 32) (cachedGrid 50 32) base50_32 = true ∧
    basicTree 50 32 base50_32 = true := by
  have h : (initialOK (boxAt 50 32) (cachedGrid 50 32) base50_32 &&
      basicTree 50 32 base50_32) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_32 : Prepared 50 32 := Or.inr ⟨base50_32,init50_32⟩
def base50_33 : Nat := baseWord 50 33
theorem init50_33 : initialOK (boxAt 50 33) (cachedGrid 50 33) base50_33 = true ∧
    basicTree 50 33 base50_33 = true := by
  have h : (initialOK (boxAt 50 33) (cachedGrid 50 33) base50_33 &&
      basicTree 50 33 base50_33) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_33 : Prepared 50 33 := Or.inr ⟨base50_33,init50_33⟩
def base50_34 : Nat := baseWord 50 34
theorem init50_34 : initialOK (boxAt 50 34) (cachedGrid 50 34) base50_34 = true ∧
    basicTree 50 34 base50_34 = true := by
  have h : (initialOK (boxAt 50 34) (cachedGrid 50 34) base50_34 &&
      basicTree 50 34 base50_34) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_34 : Prepared 50 34 := Or.inr ⟨base50_34,init50_34⟩
def base50_35 : Nat := baseWord 50 35
theorem init50_35 : initialOK (boxAt 50 35) (cachedGrid 50 35) base50_35 = true ∧
    basicTree 50 35 base50_35 = true := by
  have h : (initialOK (boxAt 50 35) (cachedGrid 50 35) base50_35 &&
      basicTree 50 35 base50_35) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_35 : Prepared 50 35 := Or.inr ⟨base50_35,init50_35⟩
def base50_36 : Nat := baseWord 50 36
theorem init50_36 : initialOK (boxAt 50 36) (cachedGrid 50 36) base50_36 = true ∧
    basicTree 50 36 base50_36 = true := by
  have h : (initialOK (boxAt 50 36) (cachedGrid 50 36) base50_36 &&
      basicTree 50 36 base50_36) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_36 : Prepared 50 36 := Or.inr ⟨base50_36,init50_36⟩
def base50_37 : Nat := baseWord 50 37
theorem init50_37 : initialOK (boxAt 50 37) (cachedGrid 50 37) base50_37 = true ∧
    basicTree 50 37 base50_37 = true := by
  have h : (initialOK (boxAt 50 37) (cachedGrid 50 37) base50_37 &&
      basicTree 50 37 base50_37) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_37 : Prepared 50 37 := Or.inr ⟨base50_37,init50_37⟩
def base50_38 : Nat := baseWord 50 38
theorem init50_38 : initialOK (boxAt 50 38) (cachedGrid 50 38) base50_38 = true ∧
    basicTree 50 38 base50_38 = true := by
  have h : (initialOK (boxAt 50 38) (cachedGrid 50 38) base50_38 &&
      basicTree 50 38 base50_38) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_38 : Prepared 50 38 := Or.inr ⟨base50_38,init50_38⟩
def base50_39 : Nat := baseWord 50 39
theorem init50_39 : initialOK (boxAt 50 39) (cachedGrid 50 39) base50_39 = true ∧
    basicTree 50 39 base50_39 = true := by
  have h : (initialOK (boxAt 50 39) (cachedGrid 50 39) base50_39 &&
      basicTree 50 39 base50_39) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_39 : Prepared 50 39 := Or.inr ⟨base50_39,init50_39⟩
def base50_40 : Nat := baseWord 50 40
theorem init50_40 : initialOK (boxAt 50 40) (cachedGrid 50 40) base50_40 = true ∧
    basicTree 50 40 base50_40 = true := by
  have h : (initialOK (boxAt 50 40) (cachedGrid 50 40) base50_40 &&
      basicTree 50 40 base50_40) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_40 : Prepared 50 40 := Or.inr ⟨base50_40,init50_40⟩
def base50_41 : Nat := baseWord 50 41
theorem init50_41 : initialOK (boxAt 50 41) (cachedGrid 50 41) base50_41 = true ∧
    basicTree 50 41 base50_41 = true := by
  have h : (initialOK (boxAt 50 41) (cachedGrid 50 41) base50_41 &&
      basicTree 50 41 base50_41) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_41 : Prepared 50 41 := Or.inr ⟨base50_41,init50_41⟩
def base50_42 : Nat := baseWord 50 42
theorem init50_42 : initialOK (boxAt 50 42) (cachedGrid 50 42) base50_42 = true ∧
    basicTree 50 42 base50_42 = true := by
  have h : (initialOK (boxAt 50 42) (cachedGrid 50 42) base50_42 &&
      basicTree 50 42 base50_42) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_42 : Prepared 50 42 := Or.inr ⟨base50_42,init50_42⟩
def base50_43 : Nat := baseWord 50 43
theorem init50_43 : initialOK (boxAt 50 43) (cachedGrid 50 43) base50_43 = true ∧
    basicTree 50 43 base50_43 = true := by
  have h : (initialOK (boxAt 50 43) (cachedGrid 50 43) base50_43 &&
      basicTree 50 43 base50_43) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_43 : Prepared 50 43 := Or.inr ⟨base50_43,init50_43⟩
def base50_44 : Nat := baseWord 50 44
theorem init50_44 : initialOK (boxAt 50 44) (cachedGrid 50 44) base50_44 = true ∧
    basicTree 50 44 base50_44 = true := by
  have h : (initialOK (boxAt 50 44) (cachedGrid 50 44) base50_44 &&
      basicTree 50 44 base50_44) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_44 : Prepared 50 44 := Or.inr ⟨base50_44,init50_44⟩
def base50_45 : Nat := baseWord 50 45
theorem init50_45 : initialOK (boxAt 50 45) (cachedGrid 50 45) base50_45 = true ∧
    basicTree 50 45 base50_45 = true := by
  have h : (initialOK (boxAt 50 45) (cachedGrid 50 45) base50_45 &&
      basicTree 50 45 base50_45) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_45 : Prepared 50 45 := Or.inr ⟨base50_45,init50_45⟩
def base50_46 : Nat := baseWord 50 46
theorem init50_46 : initialOK (boxAt 50 46) (cachedGrid 50 46) base50_46 = true ∧
    basicTree 50 46 base50_46 = true := by
  have h : (initialOK (boxAt 50 46) (cachedGrid 50 46) base50_46 &&
      basicTree 50 46 base50_46) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_46 : Prepared 50 46 := Or.inr ⟨base50_46,init50_46⟩
def base50_47 : Nat := baseWord 50 47
theorem init50_47 : initialOK (boxAt 50 47) (cachedGrid 50 47) base50_47 = true ∧
    basicTree 50 47 base50_47 = true := by
  have h : (initialOK (boxAt 50 47) (cachedGrid 50 47) base50_47 &&
      basicTree 50 47 base50_47) = true := by
    rw [basicTree, treeAt_row 50 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep50_47 : Prepared 50 47 := Or.inr ⟨base50_47,init50_47⟩

end Stage8Universal.D512
