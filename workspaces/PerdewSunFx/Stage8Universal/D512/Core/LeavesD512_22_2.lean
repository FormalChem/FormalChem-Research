import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base22_32 : Nat := baseWord 22 32
theorem init22_32 : initialOK (boxAt 22 32) (cachedGrid 22 32) base22_32 = true ∧
    basicTree 22 32 base22_32 = true := by
  have h : (initialOK (boxAt 22 32) (cachedGrid 22 32) base22_32 &&
      basicTree 22 32 base22_32) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_32 : Prepared 22 32 := Or.inr ⟨base22_32,init22_32⟩
def base22_33 : Nat := baseWord 22 33
theorem init22_33 : initialOK (boxAt 22 33) (cachedGrid 22 33) base22_33 = true ∧
    basicTree 22 33 base22_33 = true := by
  have h : (initialOK (boxAt 22 33) (cachedGrid 22 33) base22_33 &&
      basicTree 22 33 base22_33) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_33 : Prepared 22 33 := Or.inr ⟨base22_33,init22_33⟩
def base22_34 : Nat := baseWord 22 34
theorem init22_34 : initialOK (boxAt 22 34) (cachedGrid 22 34) base22_34 = true ∧
    basicTree 22 34 base22_34 = true := by
  have h : (initialOK (boxAt 22 34) (cachedGrid 22 34) base22_34 &&
      basicTree 22 34 base22_34) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_34 : Prepared 22 34 := Or.inr ⟨base22_34,init22_34⟩
def base22_35 : Nat := baseWord 22 35
theorem init22_35 : initialOK (boxAt 22 35) (cachedGrid 22 35) base22_35 = true ∧
    basicTree 22 35 base22_35 = true := by
  have h : (initialOK (boxAt 22 35) (cachedGrid 22 35) base22_35 &&
      basicTree 22 35 base22_35) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_35 : Prepared 22 35 := Or.inr ⟨base22_35,init22_35⟩
def base22_36 : Nat := baseWord 22 36
theorem init22_36 : initialOK (boxAt 22 36) (cachedGrid 22 36) base22_36 = true ∧
    basicTree 22 36 base22_36 = true := by
  have h : (initialOK (boxAt 22 36) (cachedGrid 22 36) base22_36 &&
      basicTree 22 36 base22_36) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_36 : Prepared 22 36 := Or.inr ⟨base22_36,init22_36⟩
def base22_37 : Nat := baseWord 22 37
theorem init22_37 : initialOK (boxAt 22 37) (cachedGrid 22 37) base22_37 = true ∧
    basicTree 22 37 base22_37 = true := by
  have h : (initialOK (boxAt 22 37) (cachedGrid 22 37) base22_37 &&
      basicTree 22 37 base22_37) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_37 : Prepared 22 37 := Or.inr ⟨base22_37,init22_37⟩
def base22_38 : Nat := baseWord 22 38
theorem init22_38 : initialOK (boxAt 22 38) (cachedGrid 22 38) base22_38 = true ∧
    basicTree 22 38 base22_38 = true := by
  have h : (initialOK (boxAt 22 38) (cachedGrid 22 38) base22_38 &&
      basicTree 22 38 base22_38) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_38 : Prepared 22 38 := Or.inr ⟨base22_38,init22_38⟩
def base22_39 : Nat := baseWord 22 39
theorem init22_39 : initialOK (boxAt 22 39) (cachedGrid 22 39) base22_39 = true ∧
    basicTree 22 39 base22_39 = true := by
  have h : (initialOK (boxAt 22 39) (cachedGrid 22 39) base22_39 &&
      basicTree 22 39 base22_39) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_39 : Prepared 22 39 := Or.inr ⟨base22_39,init22_39⟩
def base22_40 : Nat := baseWord 22 40
theorem init22_40 : initialOK (boxAt 22 40) (cachedGrid 22 40) base22_40 = true ∧
    basicTree 22 40 base22_40 = true := by
  have h : (initialOK (boxAt 22 40) (cachedGrid 22 40) base22_40 &&
      basicTree 22 40 base22_40) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_40 : Prepared 22 40 := Or.inr ⟨base22_40,init22_40⟩
def base22_41 : Nat := baseWord 22 41
theorem init22_41 : initialOK (boxAt 22 41) (cachedGrid 22 41) base22_41 = true ∧
    basicTree 22 41 base22_41 = true := by
  have h : (initialOK (boxAt 22 41) (cachedGrid 22 41) base22_41 &&
      basicTree 22 41 base22_41) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_41 : Prepared 22 41 := Or.inr ⟨base22_41,init22_41⟩
def base22_42 : Nat := baseWord 22 42
theorem init22_42 : initialOK (boxAt 22 42) (cachedGrid 22 42) base22_42 = true ∧
    basicTree 22 42 base22_42 = true := by
  have h : (initialOK (boxAt 22 42) (cachedGrid 22 42) base22_42 &&
      basicTree 22 42 base22_42) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_42 : Prepared 22 42 := Or.inr ⟨base22_42,init22_42⟩
def base22_43 : Nat := baseWord 22 43
theorem init22_43 : initialOK (boxAt 22 43) (cachedGrid 22 43) base22_43 = true ∧
    basicTree 22 43 base22_43 = true := by
  have h : (initialOK (boxAt 22 43) (cachedGrid 22 43) base22_43 &&
      basicTree 22 43 base22_43) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_43 : Prepared 22 43 := Or.inr ⟨base22_43,init22_43⟩
def base22_44 : Nat := baseWord 22 44
theorem init22_44 : initialOK (boxAt 22 44) (cachedGrid 22 44) base22_44 = true ∧
    basicTree 22 44 base22_44 = true := by
  have h : (initialOK (boxAt 22 44) (cachedGrid 22 44) base22_44 &&
      basicTree 22 44 base22_44) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_44 : Prepared 22 44 := Or.inr ⟨base22_44,init22_44⟩
def base22_45 : Nat := baseWord 22 45
theorem init22_45 : initialOK (boxAt 22 45) (cachedGrid 22 45) base22_45 = true ∧
    basicTree 22 45 base22_45 = true := by
  have h : (initialOK (boxAt 22 45) (cachedGrid 22 45) base22_45 &&
      basicTree 22 45 base22_45) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_45 : Prepared 22 45 := Or.inr ⟨base22_45,init22_45⟩
def base22_46 : Nat := baseWord 22 46
theorem init22_46 : initialOK (boxAt 22 46) (cachedGrid 22 46) base22_46 = true ∧
    basicTree 22 46 base22_46 = true := by
  have h : (initialOK (boxAt 22 46) (cachedGrid 22 46) base22_46 &&
      basicTree 22 46 base22_46) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_46 : Prepared 22 46 := Or.inr ⟨base22_46,init22_46⟩
def base22_47 : Nat := baseWord 22 47
theorem init22_47 : initialOK (boxAt 22 47) (cachedGrid 22 47) base22_47 = true ∧
    basicTree 22 47 base22_47 = true := by
  have h : (initialOK (boxAt 22 47) (cachedGrid 22 47) base22_47 &&
      basicTree 22 47 base22_47) = true := by
    rw [basicTree, treeAt_row 22 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep22_47 : Prepared 22 47 := Or.inr ⟨base22_47,init22_47⟩

end Stage8Universal.D512
