import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base49_32 : Nat := baseWord 49 32
theorem init49_32 : initialOK (boxAt 49 32) (cachedGrid 49 32) base49_32 = true ∧
    basicTree 49 32 base49_32 = true := by
  have h : (initialOK (boxAt 49 32) (cachedGrid 49 32) base49_32 &&
      basicTree 49 32 base49_32) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_32 : Prepared 49 32 := Or.inr ⟨base49_32,init49_32⟩
def base49_33 : Nat := baseWord 49 33
theorem init49_33 : initialOK (boxAt 49 33) (cachedGrid 49 33) base49_33 = true ∧
    basicTree 49 33 base49_33 = true := by
  have h : (initialOK (boxAt 49 33) (cachedGrid 49 33) base49_33 &&
      basicTree 49 33 base49_33) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_33 : Prepared 49 33 := Or.inr ⟨base49_33,init49_33⟩
def base49_34 : Nat := baseWord 49 34
theorem init49_34 : initialOK (boxAt 49 34) (cachedGrid 49 34) base49_34 = true ∧
    basicTree 49 34 base49_34 = true := by
  have h : (initialOK (boxAt 49 34) (cachedGrid 49 34) base49_34 &&
      basicTree 49 34 base49_34) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_34 : Prepared 49 34 := Or.inr ⟨base49_34,init49_34⟩
def base49_35 : Nat := baseWord 49 35
theorem init49_35 : initialOK (boxAt 49 35) (cachedGrid 49 35) base49_35 = true ∧
    basicTree 49 35 base49_35 = true := by
  have h : (initialOK (boxAt 49 35) (cachedGrid 49 35) base49_35 &&
      basicTree 49 35 base49_35) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_35 : Prepared 49 35 := Or.inr ⟨base49_35,init49_35⟩
def base49_36 : Nat := baseWord 49 36
theorem init49_36 : initialOK (boxAt 49 36) (cachedGrid 49 36) base49_36 = true ∧
    basicTree 49 36 base49_36 = true := by
  have h : (initialOK (boxAt 49 36) (cachedGrid 49 36) base49_36 &&
      basicTree 49 36 base49_36) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_36 : Prepared 49 36 := Or.inr ⟨base49_36,init49_36⟩
def base49_37 : Nat := baseWord 49 37
theorem init49_37 : initialOK (boxAt 49 37) (cachedGrid 49 37) base49_37 = true ∧
    basicTree 49 37 base49_37 = true := by
  have h : (initialOK (boxAt 49 37) (cachedGrid 49 37) base49_37 &&
      basicTree 49 37 base49_37) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_37 : Prepared 49 37 := Or.inr ⟨base49_37,init49_37⟩
def base49_38 : Nat := baseWord 49 38
theorem init49_38 : initialOK (boxAt 49 38) (cachedGrid 49 38) base49_38 = true ∧
    basicTree 49 38 base49_38 = true := by
  have h : (initialOK (boxAt 49 38) (cachedGrid 49 38) base49_38 &&
      basicTree 49 38 base49_38) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_38 : Prepared 49 38 := Or.inr ⟨base49_38,init49_38⟩
def base49_39 : Nat := baseWord 49 39
theorem init49_39 : initialOK (boxAt 49 39) (cachedGrid 49 39) base49_39 = true ∧
    basicTree 49 39 base49_39 = true := by
  have h : (initialOK (boxAt 49 39) (cachedGrid 49 39) base49_39 &&
      basicTree 49 39 base49_39) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_39 : Prepared 49 39 := Or.inr ⟨base49_39,init49_39⟩
def base49_40 : Nat := baseWord 49 40
theorem init49_40 : initialOK (boxAt 49 40) (cachedGrid 49 40) base49_40 = true ∧
    basicTree 49 40 base49_40 = true := by
  have h : (initialOK (boxAt 49 40) (cachedGrid 49 40) base49_40 &&
      basicTree 49 40 base49_40) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_40 : Prepared 49 40 := Or.inr ⟨base49_40,init49_40⟩
def base49_41 : Nat := baseWord 49 41
theorem init49_41 : initialOK (boxAt 49 41) (cachedGrid 49 41) base49_41 = true ∧
    basicTree 49 41 base49_41 = true := by
  have h : (initialOK (boxAt 49 41) (cachedGrid 49 41) base49_41 &&
      basicTree 49 41 base49_41) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_41 : Prepared 49 41 := Or.inr ⟨base49_41,init49_41⟩
def base49_42 : Nat := baseWord 49 42
theorem init49_42 : initialOK (boxAt 49 42) (cachedGrid 49 42) base49_42 = true ∧
    basicTree 49 42 base49_42 = true := by
  have h : (initialOK (boxAt 49 42) (cachedGrid 49 42) base49_42 &&
      basicTree 49 42 base49_42) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_42 : Prepared 49 42 := Or.inr ⟨base49_42,init49_42⟩
def base49_43 : Nat := baseWord 49 43
theorem init49_43 : initialOK (boxAt 49 43) (cachedGrid 49 43) base49_43 = true ∧
    basicTree 49 43 base49_43 = true := by
  have h : (initialOK (boxAt 49 43) (cachedGrid 49 43) base49_43 &&
      basicTree 49 43 base49_43) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_43 : Prepared 49 43 := Or.inr ⟨base49_43,init49_43⟩
def base49_44 : Nat := baseWord 49 44
theorem init49_44 : initialOK (boxAt 49 44) (cachedGrid 49 44) base49_44 = true ∧
    basicTree 49 44 base49_44 = true := by
  have h : (initialOK (boxAt 49 44) (cachedGrid 49 44) base49_44 &&
      basicTree 49 44 base49_44) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_44 : Prepared 49 44 := Or.inr ⟨base49_44,init49_44⟩
def base49_45 : Nat := baseWord 49 45
theorem init49_45 : initialOK (boxAt 49 45) (cachedGrid 49 45) base49_45 = true ∧
    basicTree 49 45 base49_45 = true := by
  have h : (initialOK (boxAt 49 45) (cachedGrid 49 45) base49_45 &&
      basicTree 49 45 base49_45) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_45 : Prepared 49 45 := Or.inr ⟨base49_45,init49_45⟩
def base49_46 : Nat := baseWord 49 46
theorem init49_46 : initialOK (boxAt 49 46) (cachedGrid 49 46) base49_46 = true ∧
    basicTree 49 46 base49_46 = true := by
  have h : (initialOK (boxAt 49 46) (cachedGrid 49 46) base49_46 &&
      basicTree 49 46 base49_46) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_46 : Prepared 49 46 := Or.inr ⟨base49_46,init49_46⟩
def base49_47 : Nat := baseWord 49 47
theorem init49_47 : initialOK (boxAt 49 47) (cachedGrid 49 47) base49_47 = true ∧
    basicTree 49 47 base49_47 = true := by
  have h : (initialOK (boxAt 49 47) (cachedGrid 49 47) base49_47 &&
      basicTree 49 47 base49_47) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_47 : Prepared 49 47 := Or.inr ⟨base49_47,init49_47⟩

end Stage8Universal.D512
