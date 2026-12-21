import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base20_32 : Nat := baseWord 20 32
theorem init20_32 : initialOK (boxAt 20 32) (cachedGrid 20 32) base20_32 = true ∧
    basicTree 20 32 base20_32 = true := by
  have h : (initialOK (boxAt 20 32) (cachedGrid 20 32) base20_32 &&
      basicTree 20 32 base20_32) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_32 : Prepared 20 32 := Or.inr ⟨base20_32,init20_32⟩
def base20_33 : Nat := baseWord 20 33
theorem init20_33 : initialOK (boxAt 20 33) (cachedGrid 20 33) base20_33 = true ∧
    basicTree 20 33 base20_33 = true := by
  have h : (initialOK (boxAt 20 33) (cachedGrid 20 33) base20_33 &&
      basicTree 20 33 base20_33) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_33 : Prepared 20 33 := Or.inr ⟨base20_33,init20_33⟩
def base20_34 : Nat := baseWord 20 34
theorem init20_34 : initialOK (boxAt 20 34) (cachedGrid 20 34) base20_34 = true ∧
    basicTree 20 34 base20_34 = true := by
  have h : (initialOK (boxAt 20 34) (cachedGrid 20 34) base20_34 &&
      basicTree 20 34 base20_34) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_34 : Prepared 20 34 := Or.inr ⟨base20_34,init20_34⟩
def base20_35 : Nat := baseWord 20 35
theorem init20_35 : initialOK (boxAt 20 35) (cachedGrid 20 35) base20_35 = true ∧
    basicTree 20 35 base20_35 = true := by
  have h : (initialOK (boxAt 20 35) (cachedGrid 20 35) base20_35 &&
      basicTree 20 35 base20_35) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_35 : Prepared 20 35 := Or.inr ⟨base20_35,init20_35⟩
def base20_36 : Nat := baseWord 20 36
theorem init20_36 : initialOK (boxAt 20 36) (cachedGrid 20 36) base20_36 = true ∧
    basicTree 20 36 base20_36 = true := by
  have h : (initialOK (boxAt 20 36) (cachedGrid 20 36) base20_36 &&
      basicTree 20 36 base20_36) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_36 : Prepared 20 36 := Or.inr ⟨base20_36,init20_36⟩
def base20_37 : Nat := baseWord 20 37
theorem init20_37 : initialOK (boxAt 20 37) (cachedGrid 20 37) base20_37 = true ∧
    basicTree 20 37 base20_37 = true := by
  have h : (initialOK (boxAt 20 37) (cachedGrid 20 37) base20_37 &&
      basicTree 20 37 base20_37) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_37 : Prepared 20 37 := Or.inr ⟨base20_37,init20_37⟩
def base20_38 : Nat := baseWord 20 38
theorem init20_38 : initialOK (boxAt 20 38) (cachedGrid 20 38) base20_38 = true ∧
    basicTree 20 38 base20_38 = true := by
  have h : (initialOK (boxAt 20 38) (cachedGrid 20 38) base20_38 &&
      basicTree 20 38 base20_38) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_38 : Prepared 20 38 := Or.inr ⟨base20_38,init20_38⟩
def base20_39 : Nat := baseWord 20 39
theorem init20_39 : initialOK (boxAt 20 39) (cachedGrid 20 39) base20_39 = true ∧
    basicTree 20 39 base20_39 = true := by
  have h : (initialOK (boxAt 20 39) (cachedGrid 20 39) base20_39 &&
      basicTree 20 39 base20_39) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_39 : Prepared 20 39 := Or.inr ⟨base20_39,init20_39⟩
def base20_40 : Nat := baseWord 20 40
theorem init20_40 : initialOK (boxAt 20 40) (cachedGrid 20 40) base20_40 = true ∧
    basicTree 20 40 base20_40 = true := by
  have h : (initialOK (boxAt 20 40) (cachedGrid 20 40) base20_40 &&
      basicTree 20 40 base20_40) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_40 : Prepared 20 40 := Or.inr ⟨base20_40,init20_40⟩
def base20_41 : Nat := baseWord 20 41
theorem init20_41 : initialOK (boxAt 20 41) (cachedGrid 20 41) base20_41 = true ∧
    basicTree 20 41 base20_41 = true := by
  have h : (initialOK (boxAt 20 41) (cachedGrid 20 41) base20_41 &&
      basicTree 20 41 base20_41) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_41 : Prepared 20 41 := Or.inr ⟨base20_41,init20_41⟩
def base20_42 : Nat := baseWord 20 42
theorem init20_42 : initialOK (boxAt 20 42) (cachedGrid 20 42) base20_42 = true ∧
    basicTree 20 42 base20_42 = true := by
  have h : (initialOK (boxAt 20 42) (cachedGrid 20 42) base20_42 &&
      basicTree 20 42 base20_42) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_42 : Prepared 20 42 := Or.inr ⟨base20_42,init20_42⟩
def base20_43 : Nat := baseWord 20 43
theorem init20_43 : initialOK (boxAt 20 43) (cachedGrid 20 43) base20_43 = true ∧
    basicTree 20 43 base20_43 = true := by
  have h : (initialOK (boxAt 20 43) (cachedGrid 20 43) base20_43 &&
      basicTree 20 43 base20_43) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_43 : Prepared 20 43 := Or.inr ⟨base20_43,init20_43⟩
def base20_44 : Nat := baseWord 20 44
theorem init20_44 : initialOK (boxAt 20 44) (cachedGrid 20 44) base20_44 = true ∧
    basicTree 20 44 base20_44 = true := by
  have h : (initialOK (boxAt 20 44) (cachedGrid 20 44) base20_44 &&
      basicTree 20 44 base20_44) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_44 : Prepared 20 44 := Or.inr ⟨base20_44,init20_44⟩
def base20_45 : Nat := baseWord 20 45
theorem init20_45 : initialOK (boxAt 20 45) (cachedGrid 20 45) base20_45 = true ∧
    basicTree 20 45 base20_45 = true := by
  have h : (initialOK (boxAt 20 45) (cachedGrid 20 45) base20_45 &&
      basicTree 20 45 base20_45) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_45 : Prepared 20 45 := Or.inr ⟨base20_45,init20_45⟩
def base20_46 : Nat := baseWord 20 46
theorem init20_46 : initialOK (boxAt 20 46) (cachedGrid 20 46) base20_46 = true ∧
    basicTree 20 46 base20_46 = true := by
  have h : (initialOK (boxAt 20 46) (cachedGrid 20 46) base20_46 &&
      basicTree 20 46 base20_46) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_46 : Prepared 20 46 := Or.inr ⟨base20_46,init20_46⟩
def base20_47 : Nat := baseWord 20 47
theorem init20_47 : initialOK (boxAt 20 47) (cachedGrid 20 47) base20_47 = true ∧
    basicTree 20 47 base20_47 = true := by
  have h : (initialOK (boxAt 20 47) (cachedGrid 20 47) base20_47 &&
      basicTree 20 47 base20_47) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_47 : Prepared 20 47 := Or.inr ⟨base20_47,init20_47⟩

end Stage8Universal.D512
