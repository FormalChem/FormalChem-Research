import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_32 : Nat := baseWord 11 32
theorem init11_32 : initialOK (boxAt 11 32) (cachedGrid 11 32) base11_32 = true ∧
    basicTree 11 32 base11_32 = true := by
  have h : (initialOK (boxAt 11 32) (cachedGrid 11 32) base11_32 &&
      basicTree 11 32 base11_32) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_32 : Prepared 11 32 := Or.inr ⟨base11_32,init11_32⟩
def base11_33 : Nat := baseWord 11 33
theorem init11_33 : initialOK (boxAt 11 33) (cachedGrid 11 33) base11_33 = true ∧
    basicTree 11 33 base11_33 = true := by
  have h : (initialOK (boxAt 11 33) (cachedGrid 11 33) base11_33 &&
      basicTree 11 33 base11_33) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_33 : Prepared 11 33 := Or.inr ⟨base11_33,init11_33⟩
def base11_34 : Nat := baseWord 11 34
theorem init11_34 : initialOK (boxAt 11 34) (cachedGrid 11 34) base11_34 = true ∧
    basicTree 11 34 base11_34 = true := by
  have h : (initialOK (boxAt 11 34) (cachedGrid 11 34) base11_34 &&
      basicTree 11 34 base11_34) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_34 : Prepared 11 34 := Or.inr ⟨base11_34,init11_34⟩
def base11_35 : Nat := baseWord 11 35
theorem init11_35 : initialOK (boxAt 11 35) (cachedGrid 11 35) base11_35 = true ∧
    basicTree 11 35 base11_35 = true := by
  have h : (initialOK (boxAt 11 35) (cachedGrid 11 35) base11_35 &&
      basicTree 11 35 base11_35) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_35 : Prepared 11 35 := Or.inr ⟨base11_35,init11_35⟩
def base11_36 : Nat := baseWord 11 36
theorem init11_36 : initialOK (boxAt 11 36) (cachedGrid 11 36) base11_36 = true ∧
    basicTree 11 36 base11_36 = true := by
  have h : (initialOK (boxAt 11 36) (cachedGrid 11 36) base11_36 &&
      basicTree 11 36 base11_36) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_36 : Prepared 11 36 := Or.inr ⟨base11_36,init11_36⟩
def base11_37 : Nat := baseWord 11 37
theorem init11_37 : initialOK (boxAt 11 37) (cachedGrid 11 37) base11_37 = true ∧
    basicTree 11 37 base11_37 = true := by
  have h : (initialOK (boxAt 11 37) (cachedGrid 11 37) base11_37 &&
      basicTree 11 37 base11_37) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_37 : Prepared 11 37 := Or.inr ⟨base11_37,init11_37⟩
def base11_38 : Nat := baseWord 11 38
theorem init11_38 : initialOK (boxAt 11 38) (cachedGrid 11 38) base11_38 = true ∧
    basicTree 11 38 base11_38 = true := by
  have h : (initialOK (boxAt 11 38) (cachedGrid 11 38) base11_38 &&
      basicTree 11 38 base11_38) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_38 : Prepared 11 38 := Or.inr ⟨base11_38,init11_38⟩
def base11_39 : Nat := baseWord 11 39
theorem init11_39 : initialOK (boxAt 11 39) (cachedGrid 11 39) base11_39 = true ∧
    basicTree 11 39 base11_39 = true := by
  have h : (initialOK (boxAt 11 39) (cachedGrid 11 39) base11_39 &&
      basicTree 11 39 base11_39) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_39 : Prepared 11 39 := Or.inr ⟨base11_39,init11_39⟩
def base11_40 : Nat := baseWord 11 40
theorem init11_40 : initialOK (boxAt 11 40) (cachedGrid 11 40) base11_40 = true ∧
    basicTree 11 40 base11_40 = true := by
  have h : (initialOK (boxAt 11 40) (cachedGrid 11 40) base11_40 &&
      basicTree 11 40 base11_40) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_40 : Prepared 11 40 := Or.inr ⟨base11_40,init11_40⟩
def base11_41 : Nat := baseWord 11 41
theorem init11_41 : initialOK (boxAt 11 41) (cachedGrid 11 41) base11_41 = true ∧
    basicTree 11 41 base11_41 = true := by
  have h : (initialOK (boxAt 11 41) (cachedGrid 11 41) base11_41 &&
      basicTree 11 41 base11_41) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_41 : Prepared 11 41 := Or.inr ⟨base11_41,init11_41⟩
def base11_42 : Nat := baseWord 11 42
theorem init11_42 : initialOK (boxAt 11 42) (cachedGrid 11 42) base11_42 = true ∧
    basicTree 11 42 base11_42 = true := by
  have h : (initialOK (boxAt 11 42) (cachedGrid 11 42) base11_42 &&
      basicTree 11 42 base11_42) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_42 : Prepared 11 42 := Or.inr ⟨base11_42,init11_42⟩
def base11_43 : Nat := baseWord 11 43
theorem init11_43 : initialOK (boxAt 11 43) (cachedGrid 11 43) base11_43 = true ∧
    basicTree 11 43 base11_43 = true := by
  have h : (initialOK (boxAt 11 43) (cachedGrid 11 43) base11_43 &&
      basicTree 11 43 base11_43) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_43 : Prepared 11 43 := Or.inr ⟨base11_43,init11_43⟩
def base11_44 : Nat := baseWord 11 44
theorem init11_44 : initialOK (boxAt 11 44) (cachedGrid 11 44) base11_44 = true ∧
    basicTree 11 44 base11_44 = true := by
  have h : (initialOK (boxAt 11 44) (cachedGrid 11 44) base11_44 &&
      basicTree 11 44 base11_44) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_44 : Prepared 11 44 := Or.inr ⟨base11_44,init11_44⟩
def base11_45 : Nat := baseWord 11 45
theorem init11_45 : initialOK (boxAt 11 45) (cachedGrid 11 45) base11_45 = true ∧
    basicTree 11 45 base11_45 = true := by
  have h : (initialOK (boxAt 11 45) (cachedGrid 11 45) base11_45 &&
      basicTree 11 45 base11_45) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_45 : Prepared 11 45 := Or.inr ⟨base11_45,init11_45⟩
def base11_46 : Nat := baseWord 11 46
theorem init11_46 : initialOK (boxAt 11 46) (cachedGrid 11 46) base11_46 = true ∧
    basicTree 11 46 base11_46 = true := by
  have h : (initialOK (boxAt 11 46) (cachedGrid 11 46) base11_46 &&
      basicTree 11 46 base11_46) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_46 : Prepared 11 46 := Or.inr ⟨base11_46,init11_46⟩
def base11_47 : Nat := baseWord 11 47
theorem init11_47 : initialOK (boxAt 11 47) (cachedGrid 11 47) base11_47 = true ∧
    basicTree 11 47 base11_47 = true := by
  have h : (initialOK (boxAt 11 47) (cachedGrid 11 47) base11_47 &&
      basicTree 11 47 base11_47) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_47 : Prepared 11 47 := Or.inr ⟨base11_47,init11_47⟩

end Stage8Universal.D512
