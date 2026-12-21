import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base48_32 : Nat := baseWord 48 32
theorem init48_32 : initialOK (boxAt 48 32) (cachedGrid 48 32) base48_32 = true ∧
    basicTree 48 32 base48_32 = true := by
  have h : (initialOK (boxAt 48 32) (cachedGrid 48 32) base48_32 &&
      basicTree 48 32 base48_32) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_32 : Prepared 48 32 := Or.inr ⟨base48_32,init48_32⟩
def base48_33 : Nat := baseWord 48 33
theorem init48_33 : initialOK (boxAt 48 33) (cachedGrid 48 33) base48_33 = true ∧
    basicTree 48 33 base48_33 = true := by
  have h : (initialOK (boxAt 48 33) (cachedGrid 48 33) base48_33 &&
      basicTree 48 33 base48_33) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_33 : Prepared 48 33 := Or.inr ⟨base48_33,init48_33⟩
def base48_34 : Nat := baseWord 48 34
theorem init48_34 : initialOK (boxAt 48 34) (cachedGrid 48 34) base48_34 = true ∧
    basicTree 48 34 base48_34 = true := by
  have h : (initialOK (boxAt 48 34) (cachedGrid 48 34) base48_34 &&
      basicTree 48 34 base48_34) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_34 : Prepared 48 34 := Or.inr ⟨base48_34,init48_34⟩
def base48_35 : Nat := baseWord 48 35
theorem init48_35 : initialOK (boxAt 48 35) (cachedGrid 48 35) base48_35 = true ∧
    basicTree 48 35 base48_35 = true := by
  have h : (initialOK (boxAt 48 35) (cachedGrid 48 35) base48_35 &&
      basicTree 48 35 base48_35) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_35 : Prepared 48 35 := Or.inr ⟨base48_35,init48_35⟩
def base48_36 : Nat := baseWord 48 36
theorem init48_36 : initialOK (boxAt 48 36) (cachedGrid 48 36) base48_36 = true ∧
    basicTree 48 36 base48_36 = true := by
  have h : (initialOK (boxAt 48 36) (cachedGrid 48 36) base48_36 &&
      basicTree 48 36 base48_36) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_36 : Prepared 48 36 := Or.inr ⟨base48_36,init48_36⟩
def base48_37 : Nat := baseWord 48 37
theorem init48_37 : initialOK (boxAt 48 37) (cachedGrid 48 37) base48_37 = true ∧
    basicTree 48 37 base48_37 = true := by
  have h : (initialOK (boxAt 48 37) (cachedGrid 48 37) base48_37 &&
      basicTree 48 37 base48_37) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_37 : Prepared 48 37 := Or.inr ⟨base48_37,init48_37⟩
def base48_38 : Nat := baseWord 48 38
theorem init48_38 : initialOK (boxAt 48 38) (cachedGrid 48 38) base48_38 = true ∧
    basicTree 48 38 base48_38 = true := by
  have h : (initialOK (boxAt 48 38) (cachedGrid 48 38) base48_38 &&
      basicTree 48 38 base48_38) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_38 : Prepared 48 38 := Or.inr ⟨base48_38,init48_38⟩
def base48_39 : Nat := baseWord 48 39
theorem init48_39 : initialOK (boxAt 48 39) (cachedGrid 48 39) base48_39 = true ∧
    basicTree 48 39 base48_39 = true := by
  have h : (initialOK (boxAt 48 39) (cachedGrid 48 39) base48_39 &&
      basicTree 48 39 base48_39) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_39 : Prepared 48 39 := Or.inr ⟨base48_39,init48_39⟩
def base48_40 : Nat := baseWord 48 40
theorem init48_40 : initialOK (boxAt 48 40) (cachedGrid 48 40) base48_40 = true ∧
    basicTree 48 40 base48_40 = true := by
  have h : (initialOK (boxAt 48 40) (cachedGrid 48 40) base48_40 &&
      basicTree 48 40 base48_40) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_40 : Prepared 48 40 := Or.inr ⟨base48_40,init48_40⟩
def base48_41 : Nat := baseWord 48 41
theorem init48_41 : initialOK (boxAt 48 41) (cachedGrid 48 41) base48_41 = true ∧
    basicTree 48 41 base48_41 = true := by
  have h : (initialOK (boxAt 48 41) (cachedGrid 48 41) base48_41 &&
      basicTree 48 41 base48_41) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_41 : Prepared 48 41 := Or.inr ⟨base48_41,init48_41⟩
def base48_42 : Nat := baseWord 48 42
theorem init48_42 : initialOK (boxAt 48 42) (cachedGrid 48 42) base48_42 = true ∧
    basicTree 48 42 base48_42 = true := by
  have h : (initialOK (boxAt 48 42) (cachedGrid 48 42) base48_42 &&
      basicTree 48 42 base48_42) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_42 : Prepared 48 42 := Or.inr ⟨base48_42,init48_42⟩
def base48_43 : Nat := baseWord 48 43
theorem init48_43 : initialOK (boxAt 48 43) (cachedGrid 48 43) base48_43 = true ∧
    basicTree 48 43 base48_43 = true := by
  have h : (initialOK (boxAt 48 43) (cachedGrid 48 43) base48_43 &&
      basicTree 48 43 base48_43) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_43 : Prepared 48 43 := Or.inr ⟨base48_43,init48_43⟩
def base48_44 : Nat := baseWord 48 44
theorem init48_44 : initialOK (boxAt 48 44) (cachedGrid 48 44) base48_44 = true ∧
    basicTree 48 44 base48_44 = true := by
  have h : (initialOK (boxAt 48 44) (cachedGrid 48 44) base48_44 &&
      basicTree 48 44 base48_44) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_44 : Prepared 48 44 := Or.inr ⟨base48_44,init48_44⟩
def base48_45 : Nat := baseWord 48 45
theorem init48_45 : initialOK (boxAt 48 45) (cachedGrid 48 45) base48_45 = true ∧
    basicTree 48 45 base48_45 = true := by
  have h : (initialOK (boxAt 48 45) (cachedGrid 48 45) base48_45 &&
      basicTree 48 45 base48_45) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_45 : Prepared 48 45 := Or.inr ⟨base48_45,init48_45⟩
def base48_46 : Nat := baseWord 48 46
theorem init48_46 : initialOK (boxAt 48 46) (cachedGrid 48 46) base48_46 = true ∧
    basicTree 48 46 base48_46 = true := by
  have h : (initialOK (boxAt 48 46) (cachedGrid 48 46) base48_46 &&
      basicTree 48 46 base48_46) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_46 : Prepared 48 46 := Or.inr ⟨base48_46,init48_46⟩
def base48_47 : Nat := baseWord 48 47
theorem init48_47 : initialOK (boxAt 48 47) (cachedGrid 48 47) base48_47 = true ∧
    basicTree 48 47 base48_47 = true := by
  have h : (initialOK (boxAt 48 47) (cachedGrid 48 47) base48_47 &&
      basicTree 48 47 base48_47) = true := by
    rw [basicTree, treeAt_row 48 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep48_47 : Prepared 48 47 := Or.inr ⟨base48_47,init48_47⟩

end Stage8Universal.D512
