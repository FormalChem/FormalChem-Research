import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_32 : Nat := baseWord 4 32
theorem init4_32 : initialOK (boxAt 4 32) (cachedGrid 4 32) base4_32 = true ∧
    basicTree 4 32 base4_32 = true := by
  have h : (initialOK (boxAt 4 32) (cachedGrid 4 32) base4_32 &&
      basicTree 4 32 base4_32) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_32 : Prepared 4 32 := Or.inr ⟨base4_32,init4_32⟩
def base4_33 : Nat := baseWord 4 33
theorem init4_33 : initialOK (boxAt 4 33) (cachedGrid 4 33) base4_33 = true ∧
    basicTree 4 33 base4_33 = true := by
  have h : (initialOK (boxAt 4 33) (cachedGrid 4 33) base4_33 &&
      basicTree 4 33 base4_33) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_33 : Prepared 4 33 := Or.inr ⟨base4_33,init4_33⟩
def base4_34 : Nat := baseWord 4 34
theorem init4_34 : initialOK (boxAt 4 34) (cachedGrid 4 34) base4_34 = true ∧
    basicTree 4 34 base4_34 = true := by
  have h : (initialOK (boxAt 4 34) (cachedGrid 4 34) base4_34 &&
      basicTree 4 34 base4_34) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_34 : Prepared 4 34 := Or.inr ⟨base4_34,init4_34⟩
def base4_35 : Nat := baseWord 4 35
theorem init4_35 : initialOK (boxAt 4 35) (cachedGrid 4 35) base4_35 = true ∧
    basicTree 4 35 base4_35 = true := by
  have h : (initialOK (boxAt 4 35) (cachedGrid 4 35) base4_35 &&
      basicTree 4 35 base4_35) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_35 : Prepared 4 35 := Or.inr ⟨base4_35,init4_35⟩
def base4_36 : Nat := baseWord 4 36
theorem init4_36 : initialOK (boxAt 4 36) (cachedGrid 4 36) base4_36 = true ∧
    basicTree 4 36 base4_36 = true := by
  have h : (initialOK (boxAt 4 36) (cachedGrid 4 36) base4_36 &&
      basicTree 4 36 base4_36) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_36 : Prepared 4 36 := Or.inr ⟨base4_36,init4_36⟩
def base4_37 : Nat := baseWord 4 37
theorem init4_37 : initialOK (boxAt 4 37) (cachedGrid 4 37) base4_37 = true ∧
    basicTree 4 37 base4_37 = true := by
  have h : (initialOK (boxAt 4 37) (cachedGrid 4 37) base4_37 &&
      basicTree 4 37 base4_37) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_37 : Prepared 4 37 := Or.inr ⟨base4_37,init4_37⟩
def base4_38 : Nat := baseWord 4 38
theorem init4_38 : initialOK (boxAt 4 38) (cachedGrid 4 38) base4_38 = true ∧
    basicTree 4 38 base4_38 = true := by
  have h : (initialOK (boxAt 4 38) (cachedGrid 4 38) base4_38 &&
      basicTree 4 38 base4_38) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_38 : Prepared 4 38 := Or.inr ⟨base4_38,init4_38⟩
def base4_39 : Nat := baseWord 4 39
theorem init4_39 : initialOK (boxAt 4 39) (cachedGrid 4 39) base4_39 = true ∧
    basicTree 4 39 base4_39 = true := by
  have h : (initialOK (boxAt 4 39) (cachedGrid 4 39) base4_39 &&
      basicTree 4 39 base4_39) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_39 : Prepared 4 39 := Or.inr ⟨base4_39,init4_39⟩
def base4_40 : Nat := baseWord 4 40
theorem init4_40 : initialOK (boxAt 4 40) (cachedGrid 4 40) base4_40 = true ∧
    basicTree 4 40 base4_40 = true := by
  have h : (initialOK (boxAt 4 40) (cachedGrid 4 40) base4_40 &&
      basicTree 4 40 base4_40) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_40 : Prepared 4 40 := Or.inr ⟨base4_40,init4_40⟩
def base4_41 : Nat := baseWord 4 41
theorem init4_41 : initialOK (boxAt 4 41) (cachedGrid 4 41) base4_41 = true ∧
    basicTree 4 41 base4_41 = true := by
  have h : (initialOK (boxAt 4 41) (cachedGrid 4 41) base4_41 &&
      basicTree 4 41 base4_41) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_41 : Prepared 4 41 := Or.inr ⟨base4_41,init4_41⟩
def base4_42 : Nat := baseWord 4 42
theorem init4_42 : initialOK (boxAt 4 42) (cachedGrid 4 42) base4_42 = true ∧
    basicTree 4 42 base4_42 = true := by
  have h : (initialOK (boxAt 4 42) (cachedGrid 4 42) base4_42 &&
      basicTree 4 42 base4_42) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_42 : Prepared 4 42 := Or.inr ⟨base4_42,init4_42⟩
def base4_43 : Nat := baseWord 4 43
theorem init4_43 : initialOK (boxAt 4 43) (cachedGrid 4 43) base4_43 = true ∧
    basicTree 4 43 base4_43 = true := by
  have h : (initialOK (boxAt 4 43) (cachedGrid 4 43) base4_43 &&
      basicTree 4 43 base4_43) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_43 : Prepared 4 43 := Or.inr ⟨base4_43,init4_43⟩
def base4_44 : Nat := baseWord 4 44
theorem init4_44 : initialOK (boxAt 4 44) (cachedGrid 4 44) base4_44 = true ∧
    basicTree 4 44 base4_44 = true := by
  have h : (initialOK (boxAt 4 44) (cachedGrid 4 44) base4_44 &&
      basicTree 4 44 base4_44) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_44 : Prepared 4 44 := Or.inr ⟨base4_44,init4_44⟩
def base4_45 : Nat := baseWord 4 45
theorem init4_45 : initialOK (boxAt 4 45) (cachedGrid 4 45) base4_45 = true ∧
    basicTree 4 45 base4_45 = true := by
  have h : (initialOK (boxAt 4 45) (cachedGrid 4 45) base4_45 &&
      basicTree 4 45 base4_45) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_45 : Prepared 4 45 := Or.inr ⟨base4_45,init4_45⟩
def base4_46 : Nat := baseWord 4 46
theorem init4_46 : initialOK (boxAt 4 46) (cachedGrid 4 46) base4_46 = true ∧
    basicTree 4 46 base4_46 = true := by
  have h : (initialOK (boxAt 4 46) (cachedGrid 4 46) base4_46 &&
      basicTree 4 46 base4_46) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_46 : Prepared 4 46 := Or.inr ⟨base4_46,init4_46⟩
def base4_47 : Nat := baseWord 4 47
theorem init4_47 : initialOK (boxAt 4 47) (cachedGrid 4 47) base4_47 = true ∧
    basicTree 4 47 base4_47 = true := by
  have h : (initialOK (boxAt 4 47) (cachedGrid 4 47) base4_47 &&
      basicTree 4 47 base4_47) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_47 : Prepared 4 47 := Or.inr ⟨base4_47,init4_47⟩

end Stage8Universal.D512
