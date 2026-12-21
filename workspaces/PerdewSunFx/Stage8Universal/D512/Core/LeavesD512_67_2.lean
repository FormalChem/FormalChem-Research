import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base67_32 : Nat := baseWord 67 32
theorem init67_32 : initialOK (boxAt 67 32) (cachedGrid 67 32) base67_32 = true ∧
    basicTree 67 32 base67_32 = true := by
  have h : (initialOK (boxAt 67 32) (cachedGrid 67 32) base67_32 &&
      basicTree 67 32 base67_32) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_32 : Prepared 67 32 := Or.inr ⟨base67_32,init67_32⟩
def base67_33 : Nat := baseWord 67 33
theorem init67_33 : initialOK (boxAt 67 33) (cachedGrid 67 33) base67_33 = true ∧
    basicTree 67 33 base67_33 = true := by
  have h : (initialOK (boxAt 67 33) (cachedGrid 67 33) base67_33 &&
      basicTree 67 33 base67_33) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_33 : Prepared 67 33 := Or.inr ⟨base67_33,init67_33⟩
def base67_34 : Nat := baseWord 67 34
theorem init67_34 : initialOK (boxAt 67 34) (cachedGrid 67 34) base67_34 = true ∧
    basicTree 67 34 base67_34 = true := by
  have h : (initialOK (boxAt 67 34) (cachedGrid 67 34) base67_34 &&
      basicTree 67 34 base67_34) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_34 : Prepared 67 34 := Or.inr ⟨base67_34,init67_34⟩
def base67_35 : Nat := baseWord 67 35
theorem init67_35 : initialOK (boxAt 67 35) (cachedGrid 67 35) base67_35 = true ∧
    basicTree 67 35 base67_35 = true := by
  have h : (initialOK (boxAt 67 35) (cachedGrid 67 35) base67_35 &&
      basicTree 67 35 base67_35) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_35 : Prepared 67 35 := Or.inr ⟨base67_35,init67_35⟩
def base67_36 : Nat := baseWord 67 36
theorem init67_36 : initialOK (boxAt 67 36) (cachedGrid 67 36) base67_36 = true ∧
    basicTree 67 36 base67_36 = true := by
  have h : (initialOK (boxAt 67 36) (cachedGrid 67 36) base67_36 &&
      basicTree 67 36 base67_36) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_36 : Prepared 67 36 := Or.inr ⟨base67_36,init67_36⟩
def base67_37 : Nat := baseWord 67 37
theorem init67_37 : initialOK (boxAt 67 37) (cachedGrid 67 37) base67_37 = true ∧
    basicTree 67 37 base67_37 = true := by
  have h : (initialOK (boxAt 67 37) (cachedGrid 67 37) base67_37 &&
      basicTree 67 37 base67_37) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_37 : Prepared 67 37 := Or.inr ⟨base67_37,init67_37⟩
def base67_38 : Nat := baseWord 67 38
theorem init67_38 : initialOK (boxAt 67 38) (cachedGrid 67 38) base67_38 = true ∧
    basicTree 67 38 base67_38 = true := by
  have h : (initialOK (boxAt 67 38) (cachedGrid 67 38) base67_38 &&
      basicTree 67 38 base67_38) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_38 : Prepared 67 38 := Or.inr ⟨base67_38,init67_38⟩
def base67_39 : Nat := baseWord 67 39
theorem init67_39 : initialOK (boxAt 67 39) (cachedGrid 67 39) base67_39 = true ∧
    basicTree 67 39 base67_39 = true := by
  have h : (initialOK (boxAt 67 39) (cachedGrid 67 39) base67_39 &&
      basicTree 67 39 base67_39) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_39 : Prepared 67 39 := Or.inr ⟨base67_39,init67_39⟩
def base67_40 : Nat := baseWord 67 40
theorem init67_40 : initialOK (boxAt 67 40) (cachedGrid 67 40) base67_40 = true ∧
    basicTree 67 40 base67_40 = true := by
  have h : (initialOK (boxAt 67 40) (cachedGrid 67 40) base67_40 &&
      basicTree 67 40 base67_40) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_40 : Prepared 67 40 := Or.inr ⟨base67_40,init67_40⟩
def base67_41 : Nat := baseWord 67 41
theorem init67_41 : initialOK (boxAt 67 41) (cachedGrid 67 41) base67_41 = true ∧
    basicTree 67 41 base67_41 = true := by
  have h : (initialOK (boxAt 67 41) (cachedGrid 67 41) base67_41 &&
      basicTree 67 41 base67_41) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_41 : Prepared 67 41 := Or.inr ⟨base67_41,init67_41⟩
def base67_42 : Nat := baseWord 67 42
theorem init67_42 : initialOK (boxAt 67 42) (cachedGrid 67 42) base67_42 = true ∧
    basicTree 67 42 base67_42 = true := by
  have h : (initialOK (boxAt 67 42) (cachedGrid 67 42) base67_42 &&
      basicTree 67 42 base67_42) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_42 : Prepared 67 42 := Or.inr ⟨base67_42,init67_42⟩
def base67_43 : Nat := baseWord 67 43
theorem init67_43 : initialOK (boxAt 67 43) (cachedGrid 67 43) base67_43 = true ∧
    basicTree 67 43 base67_43 = true := by
  have h : (initialOK (boxAt 67 43) (cachedGrid 67 43) base67_43 &&
      basicTree 67 43 base67_43) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_43 : Prepared 67 43 := Or.inr ⟨base67_43,init67_43⟩
def base67_44 : Nat := baseWord 67 44
theorem init67_44 : initialOK (boxAt 67 44) (cachedGrid 67 44) base67_44 = true ∧
    basicTree 67 44 base67_44 = true := by
  have h : (initialOK (boxAt 67 44) (cachedGrid 67 44) base67_44 &&
      basicTree 67 44 base67_44) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_44 : Prepared 67 44 := Or.inr ⟨base67_44,init67_44⟩
def base67_45 : Nat := baseWord 67 45
theorem init67_45 : initialOK (boxAt 67 45) (cachedGrid 67 45) base67_45 = true ∧
    basicTree 67 45 base67_45 = true := by
  have h : (initialOK (boxAt 67 45) (cachedGrid 67 45) base67_45 &&
      basicTree 67 45 base67_45) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_45 : Prepared 67 45 := Or.inr ⟨base67_45,init67_45⟩
def base67_46 : Nat := baseWord 67 46
theorem init67_46 : initialOK (boxAt 67 46) (cachedGrid 67 46) base67_46 = true ∧
    basicTree 67 46 base67_46 = true := by
  have h : (initialOK (boxAt 67 46) (cachedGrid 67 46) base67_46 &&
      basicTree 67 46 base67_46) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_46 : Prepared 67 46 := Or.inr ⟨base67_46,init67_46⟩
def base67_47 : Nat := baseWord 67 47
theorem init67_47 : initialOK (boxAt 67 47) (cachedGrid 67 47) base67_47 = true ∧
    basicTree 67 47 base67_47 = true := by
  have h : (initialOK (boxAt 67 47) (cachedGrid 67 47) base67_47 &&
      basicTree 67 47 base67_47) = true := by
    rw [basicTree, treeAt_row 67 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep67_47 : Prepared 67 47 := Or.inr ⟨base67_47,init67_47⟩

end Stage8Universal.D512
