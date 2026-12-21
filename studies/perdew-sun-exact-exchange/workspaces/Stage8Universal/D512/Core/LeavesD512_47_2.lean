import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base47_32 : Nat := baseWord 47 32
theorem init47_32 : initialOK (boxAt 47 32) (cachedGrid 47 32) base47_32 = true ∧
    basicTree 47 32 base47_32 = true := by
  have h : (initialOK (boxAt 47 32) (cachedGrid 47 32) base47_32 &&
      basicTree 47 32 base47_32) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_32 : Prepared 47 32 := Or.inr ⟨base47_32,init47_32⟩
def base47_33 : Nat := baseWord 47 33
theorem init47_33 : initialOK (boxAt 47 33) (cachedGrid 47 33) base47_33 = true ∧
    basicTree 47 33 base47_33 = true := by
  have h : (initialOK (boxAt 47 33) (cachedGrid 47 33) base47_33 &&
      basicTree 47 33 base47_33) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_33 : Prepared 47 33 := Or.inr ⟨base47_33,init47_33⟩
def base47_34 : Nat := baseWord 47 34
theorem init47_34 : initialOK (boxAt 47 34) (cachedGrid 47 34) base47_34 = true ∧
    basicTree 47 34 base47_34 = true := by
  have h : (initialOK (boxAt 47 34) (cachedGrid 47 34) base47_34 &&
      basicTree 47 34 base47_34) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_34 : Prepared 47 34 := Or.inr ⟨base47_34,init47_34⟩
def base47_35 : Nat := baseWord 47 35
theorem init47_35 : initialOK (boxAt 47 35) (cachedGrid 47 35) base47_35 = true ∧
    basicTree 47 35 base47_35 = true := by
  have h : (initialOK (boxAt 47 35) (cachedGrid 47 35) base47_35 &&
      basicTree 47 35 base47_35) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_35 : Prepared 47 35 := Or.inr ⟨base47_35,init47_35⟩
def base47_36 : Nat := baseWord 47 36
theorem init47_36 : initialOK (boxAt 47 36) (cachedGrid 47 36) base47_36 = true ∧
    basicTree 47 36 base47_36 = true := by
  have h : (initialOK (boxAt 47 36) (cachedGrid 47 36) base47_36 &&
      basicTree 47 36 base47_36) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_36 : Prepared 47 36 := Or.inr ⟨base47_36,init47_36⟩
def base47_37 : Nat := baseWord 47 37
theorem init47_37 : initialOK (boxAt 47 37) (cachedGrid 47 37) base47_37 = true ∧
    basicTree 47 37 base47_37 = true := by
  have h : (initialOK (boxAt 47 37) (cachedGrid 47 37) base47_37 &&
      basicTree 47 37 base47_37) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_37 : Prepared 47 37 := Or.inr ⟨base47_37,init47_37⟩
def base47_38 : Nat := baseWord 47 38
theorem init47_38 : initialOK (boxAt 47 38) (cachedGrid 47 38) base47_38 = true ∧
    basicTree 47 38 base47_38 = true := by
  have h : (initialOK (boxAt 47 38) (cachedGrid 47 38) base47_38 &&
      basicTree 47 38 base47_38) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_38 : Prepared 47 38 := Or.inr ⟨base47_38,init47_38⟩
def base47_39 : Nat := baseWord 47 39
theorem init47_39 : initialOK (boxAt 47 39) (cachedGrid 47 39) base47_39 = true ∧
    basicTree 47 39 base47_39 = true := by
  have h : (initialOK (boxAt 47 39) (cachedGrid 47 39) base47_39 &&
      basicTree 47 39 base47_39) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_39 : Prepared 47 39 := Or.inr ⟨base47_39,init47_39⟩
def base47_40 : Nat := baseWord 47 40
theorem init47_40 : initialOK (boxAt 47 40) (cachedGrid 47 40) base47_40 = true ∧
    basicTree 47 40 base47_40 = true := by
  have h : (initialOK (boxAt 47 40) (cachedGrid 47 40) base47_40 &&
      basicTree 47 40 base47_40) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_40 : Prepared 47 40 := Or.inr ⟨base47_40,init47_40⟩
def base47_41 : Nat := baseWord 47 41
theorem init47_41 : initialOK (boxAt 47 41) (cachedGrid 47 41) base47_41 = true ∧
    basicTree 47 41 base47_41 = true := by
  have h : (initialOK (boxAt 47 41) (cachedGrid 47 41) base47_41 &&
      basicTree 47 41 base47_41) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_41 : Prepared 47 41 := Or.inr ⟨base47_41,init47_41⟩
def base47_42 : Nat := baseWord 47 42
theorem init47_42 : initialOK (boxAt 47 42) (cachedGrid 47 42) base47_42 = true ∧
    basicTree 47 42 base47_42 = true := by
  have h : (initialOK (boxAt 47 42) (cachedGrid 47 42) base47_42 &&
      basicTree 47 42 base47_42) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_42 : Prepared 47 42 := Or.inr ⟨base47_42,init47_42⟩
def base47_43 : Nat := baseWord 47 43
theorem init47_43 : initialOK (boxAt 47 43) (cachedGrid 47 43) base47_43 = true ∧
    basicTree 47 43 base47_43 = true := by
  have h : (initialOK (boxAt 47 43) (cachedGrid 47 43) base47_43 &&
      basicTree 47 43 base47_43) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_43 : Prepared 47 43 := Or.inr ⟨base47_43,init47_43⟩
def base47_44 : Nat := baseWord 47 44
theorem init47_44 : initialOK (boxAt 47 44) (cachedGrid 47 44) base47_44 = true ∧
    basicTree 47 44 base47_44 = true := by
  have h : (initialOK (boxAt 47 44) (cachedGrid 47 44) base47_44 &&
      basicTree 47 44 base47_44) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_44 : Prepared 47 44 := Or.inr ⟨base47_44,init47_44⟩
def base47_45 : Nat := baseWord 47 45
theorem init47_45 : initialOK (boxAt 47 45) (cachedGrid 47 45) base47_45 = true ∧
    basicTree 47 45 base47_45 = true := by
  have h : (initialOK (boxAt 47 45) (cachedGrid 47 45) base47_45 &&
      basicTree 47 45 base47_45) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_45 : Prepared 47 45 := Or.inr ⟨base47_45,init47_45⟩
def base47_46 : Nat := baseWord 47 46
theorem init47_46 : initialOK (boxAt 47 46) (cachedGrid 47 46) base47_46 = true ∧
    basicTree 47 46 base47_46 = true := by
  have h : (initialOK (boxAt 47 46) (cachedGrid 47 46) base47_46 &&
      basicTree 47 46 base47_46) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_46 : Prepared 47 46 := Or.inr ⟨base47_46,init47_46⟩
def base47_47 : Nat := baseWord 47 47
theorem init47_47 : initialOK (boxAt 47 47) (cachedGrid 47 47) base47_47 = true ∧
    basicTree 47 47 base47_47 = true := by
  have h : (initialOK (boxAt 47 47) (cachedGrid 47 47) base47_47 &&
      basicTree 47 47 base47_47) = true := by
    rw [basicTree, treeAt_row 47 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep47_47 : Prepared 47 47 := Or.inr ⟨base47_47,init47_47⟩

end Stage8Universal.D512
