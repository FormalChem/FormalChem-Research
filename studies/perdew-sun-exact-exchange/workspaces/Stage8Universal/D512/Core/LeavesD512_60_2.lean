import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base60_32 : Nat := baseWord 60 32
theorem init60_32 : initialOK (boxAt 60 32) (cachedGrid 60 32) base60_32 = true ∧
    basicTree 60 32 base60_32 = true := by
  have h : (initialOK (boxAt 60 32) (cachedGrid 60 32) base60_32 &&
      basicTree 60 32 base60_32) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_32 : Prepared 60 32 := Or.inr ⟨base60_32,init60_32⟩
def base60_33 : Nat := baseWord 60 33
theorem init60_33 : initialOK (boxAt 60 33) (cachedGrid 60 33) base60_33 = true ∧
    basicTree 60 33 base60_33 = true := by
  have h : (initialOK (boxAt 60 33) (cachedGrid 60 33) base60_33 &&
      basicTree 60 33 base60_33) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_33 : Prepared 60 33 := Or.inr ⟨base60_33,init60_33⟩
def base60_34 : Nat := baseWord 60 34
theorem init60_34 : initialOK (boxAt 60 34) (cachedGrid 60 34) base60_34 = true ∧
    basicTree 60 34 base60_34 = true := by
  have h : (initialOK (boxAt 60 34) (cachedGrid 60 34) base60_34 &&
      basicTree 60 34 base60_34) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_34 : Prepared 60 34 := Or.inr ⟨base60_34,init60_34⟩
def base60_35 : Nat := baseWord 60 35
theorem init60_35 : initialOK (boxAt 60 35) (cachedGrid 60 35) base60_35 = true ∧
    basicTree 60 35 base60_35 = true := by
  have h : (initialOK (boxAt 60 35) (cachedGrid 60 35) base60_35 &&
      basicTree 60 35 base60_35) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_35 : Prepared 60 35 := Or.inr ⟨base60_35,init60_35⟩
def base60_36 : Nat := baseWord 60 36
theorem init60_36 : initialOK (boxAt 60 36) (cachedGrid 60 36) base60_36 = true ∧
    basicTree 60 36 base60_36 = true := by
  have h : (initialOK (boxAt 60 36) (cachedGrid 60 36) base60_36 &&
      basicTree 60 36 base60_36) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_36 : Prepared 60 36 := Or.inr ⟨base60_36,init60_36⟩
def base60_37 : Nat := baseWord 60 37
theorem init60_37 : initialOK (boxAt 60 37) (cachedGrid 60 37) base60_37 = true ∧
    basicTree 60 37 base60_37 = true := by
  have h : (initialOK (boxAt 60 37) (cachedGrid 60 37) base60_37 &&
      basicTree 60 37 base60_37) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_37 : Prepared 60 37 := Or.inr ⟨base60_37,init60_37⟩
def base60_38 : Nat := baseWord 60 38
theorem init60_38 : initialOK (boxAt 60 38) (cachedGrid 60 38) base60_38 = true ∧
    basicTree 60 38 base60_38 = true := by
  have h : (initialOK (boxAt 60 38) (cachedGrid 60 38) base60_38 &&
      basicTree 60 38 base60_38) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_38 : Prepared 60 38 := Or.inr ⟨base60_38,init60_38⟩
def base60_39 : Nat := baseWord 60 39
theorem init60_39 : initialOK (boxAt 60 39) (cachedGrid 60 39) base60_39 = true ∧
    basicTree 60 39 base60_39 = true := by
  have h : (initialOK (boxAt 60 39) (cachedGrid 60 39) base60_39 &&
      basicTree 60 39 base60_39) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_39 : Prepared 60 39 := Or.inr ⟨base60_39,init60_39⟩
def base60_40 : Nat := baseWord 60 40
theorem init60_40 : initialOK (boxAt 60 40) (cachedGrid 60 40) base60_40 = true ∧
    basicTree 60 40 base60_40 = true := by
  have h : (initialOK (boxAt 60 40) (cachedGrid 60 40) base60_40 &&
      basicTree 60 40 base60_40) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_40 : Prepared 60 40 := Or.inr ⟨base60_40,init60_40⟩
def base60_41 : Nat := baseWord 60 41
theorem init60_41 : initialOK (boxAt 60 41) (cachedGrid 60 41) base60_41 = true ∧
    basicTree 60 41 base60_41 = true := by
  have h : (initialOK (boxAt 60 41) (cachedGrid 60 41) base60_41 &&
      basicTree 60 41 base60_41) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_41 : Prepared 60 41 := Or.inr ⟨base60_41,init60_41⟩
def base60_42 : Nat := baseWord 60 42
theorem init60_42 : initialOK (boxAt 60 42) (cachedGrid 60 42) base60_42 = true ∧
    basicTree 60 42 base60_42 = true := by
  have h : (initialOK (boxAt 60 42) (cachedGrid 60 42) base60_42 &&
      basicTree 60 42 base60_42) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_42 : Prepared 60 42 := Or.inr ⟨base60_42,init60_42⟩
def base60_43 : Nat := baseWord 60 43
theorem init60_43 : initialOK (boxAt 60 43) (cachedGrid 60 43) base60_43 = true ∧
    basicTree 60 43 base60_43 = true := by
  have h : (initialOK (boxAt 60 43) (cachedGrid 60 43) base60_43 &&
      basicTree 60 43 base60_43) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_43 : Prepared 60 43 := Or.inr ⟨base60_43,init60_43⟩
def base60_44 : Nat := baseWord 60 44
theorem init60_44 : initialOK (boxAt 60 44) (cachedGrid 60 44) base60_44 = true ∧
    basicTree 60 44 base60_44 = true := by
  have h : (initialOK (boxAt 60 44) (cachedGrid 60 44) base60_44 &&
      basicTree 60 44 base60_44) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_44 : Prepared 60 44 := Or.inr ⟨base60_44,init60_44⟩
def base60_45 : Nat := baseWord 60 45
theorem init60_45 : initialOK (boxAt 60 45) (cachedGrid 60 45) base60_45 = true ∧
    basicTree 60 45 base60_45 = true := by
  have h : (initialOK (boxAt 60 45) (cachedGrid 60 45) base60_45 &&
      basicTree 60 45 base60_45) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_45 : Prepared 60 45 := Or.inr ⟨base60_45,init60_45⟩
def base60_46 : Nat := baseWord 60 46
theorem init60_46 : initialOK (boxAt 60 46) (cachedGrid 60 46) base60_46 = true ∧
    basicTree 60 46 base60_46 = true := by
  have h : (initialOK (boxAt 60 46) (cachedGrid 60 46) base60_46 &&
      basicTree 60 46 base60_46) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_46 : Prepared 60 46 := Or.inr ⟨base60_46,init60_46⟩
def base60_47 : Nat := baseWord 60 47
theorem init60_47 : initialOK (boxAt 60 47) (cachedGrid 60 47) base60_47 = true ∧
    basicTree 60 47 base60_47 = true := by
  have h : (initialOK (boxAt 60 47) (cachedGrid 60 47) base60_47 &&
      basicTree 60 47 base60_47) = true := by
    rw [basicTree, treeAt_row 60 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep60_47 : Prepared 60 47 := Or.inr ⟨base60_47,init60_47⟩

end Stage8Universal.D512
