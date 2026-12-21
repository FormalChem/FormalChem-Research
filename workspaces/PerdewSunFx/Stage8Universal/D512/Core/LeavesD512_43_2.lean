import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base43_32 : Nat := baseWord 43 32
theorem init43_32 : initialOK (boxAt 43 32) (cachedGrid 43 32) base43_32 = true ∧
    basicTree 43 32 base43_32 = true := by
  have h : (initialOK (boxAt 43 32) (cachedGrid 43 32) base43_32 &&
      basicTree 43 32 base43_32) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_32 : Prepared 43 32 := Or.inr ⟨base43_32,init43_32⟩
def base43_33 : Nat := baseWord 43 33
theorem init43_33 : initialOK (boxAt 43 33) (cachedGrid 43 33) base43_33 = true ∧
    basicTree 43 33 base43_33 = true := by
  have h : (initialOK (boxAt 43 33) (cachedGrid 43 33) base43_33 &&
      basicTree 43 33 base43_33) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_33 : Prepared 43 33 := Or.inr ⟨base43_33,init43_33⟩
def base43_34 : Nat := baseWord 43 34
theorem init43_34 : initialOK (boxAt 43 34) (cachedGrid 43 34) base43_34 = true ∧
    basicTree 43 34 base43_34 = true := by
  have h : (initialOK (boxAt 43 34) (cachedGrid 43 34) base43_34 &&
      basicTree 43 34 base43_34) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_34 : Prepared 43 34 := Or.inr ⟨base43_34,init43_34⟩
def base43_35 : Nat := baseWord 43 35
theorem init43_35 : initialOK (boxAt 43 35) (cachedGrid 43 35) base43_35 = true ∧
    basicTree 43 35 base43_35 = true := by
  have h : (initialOK (boxAt 43 35) (cachedGrid 43 35) base43_35 &&
      basicTree 43 35 base43_35) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_35 : Prepared 43 35 := Or.inr ⟨base43_35,init43_35⟩
def base43_36 : Nat := baseWord 43 36
theorem init43_36 : initialOK (boxAt 43 36) (cachedGrid 43 36) base43_36 = true ∧
    basicTree 43 36 base43_36 = true := by
  have h : (initialOK (boxAt 43 36) (cachedGrid 43 36) base43_36 &&
      basicTree 43 36 base43_36) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_36 : Prepared 43 36 := Or.inr ⟨base43_36,init43_36⟩
def base43_37 : Nat := baseWord 43 37
theorem init43_37 : initialOK (boxAt 43 37) (cachedGrid 43 37) base43_37 = true ∧
    basicTree 43 37 base43_37 = true := by
  have h : (initialOK (boxAt 43 37) (cachedGrid 43 37) base43_37 &&
      basicTree 43 37 base43_37) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_37 : Prepared 43 37 := Or.inr ⟨base43_37,init43_37⟩
def base43_38 : Nat := baseWord 43 38
theorem init43_38 : initialOK (boxAt 43 38) (cachedGrid 43 38) base43_38 = true ∧
    basicTree 43 38 base43_38 = true := by
  have h : (initialOK (boxAt 43 38) (cachedGrid 43 38) base43_38 &&
      basicTree 43 38 base43_38) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_38 : Prepared 43 38 := Or.inr ⟨base43_38,init43_38⟩
def base43_39 : Nat := baseWord 43 39
theorem init43_39 : initialOK (boxAt 43 39) (cachedGrid 43 39) base43_39 = true ∧
    basicTree 43 39 base43_39 = true := by
  have h : (initialOK (boxAt 43 39) (cachedGrid 43 39) base43_39 &&
      basicTree 43 39 base43_39) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_39 : Prepared 43 39 := Or.inr ⟨base43_39,init43_39⟩
def base43_40 : Nat := baseWord 43 40
theorem init43_40 : initialOK (boxAt 43 40) (cachedGrid 43 40) base43_40 = true ∧
    basicTree 43 40 base43_40 = true := by
  have h : (initialOK (boxAt 43 40) (cachedGrid 43 40) base43_40 &&
      basicTree 43 40 base43_40) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_40 : Prepared 43 40 := Or.inr ⟨base43_40,init43_40⟩
def base43_41 : Nat := baseWord 43 41
theorem init43_41 : initialOK (boxAt 43 41) (cachedGrid 43 41) base43_41 = true ∧
    basicTree 43 41 base43_41 = true := by
  have h : (initialOK (boxAt 43 41) (cachedGrid 43 41) base43_41 &&
      basicTree 43 41 base43_41) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_41 : Prepared 43 41 := Or.inr ⟨base43_41,init43_41⟩
def base43_42 : Nat := baseWord 43 42
theorem init43_42 : initialOK (boxAt 43 42) (cachedGrid 43 42) base43_42 = true ∧
    basicTree 43 42 base43_42 = true := by
  have h : (initialOK (boxAt 43 42) (cachedGrid 43 42) base43_42 &&
      basicTree 43 42 base43_42) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_42 : Prepared 43 42 := Or.inr ⟨base43_42,init43_42⟩
def base43_43 : Nat := baseWord 43 43
theorem init43_43 : initialOK (boxAt 43 43) (cachedGrid 43 43) base43_43 = true ∧
    basicTree 43 43 base43_43 = true := by
  have h : (initialOK (boxAt 43 43) (cachedGrid 43 43) base43_43 &&
      basicTree 43 43 base43_43) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_43 : Prepared 43 43 := Or.inr ⟨base43_43,init43_43⟩
def base43_44 : Nat := baseWord 43 44
theorem init43_44 : initialOK (boxAt 43 44) (cachedGrid 43 44) base43_44 = true ∧
    basicTree 43 44 base43_44 = true := by
  have h : (initialOK (boxAt 43 44) (cachedGrid 43 44) base43_44 &&
      basicTree 43 44 base43_44) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_44 : Prepared 43 44 := Or.inr ⟨base43_44,init43_44⟩
def base43_45 : Nat := baseWord 43 45
theorem init43_45 : initialOK (boxAt 43 45) (cachedGrid 43 45) base43_45 = true ∧
    basicTree 43 45 base43_45 = true := by
  have h : (initialOK (boxAt 43 45) (cachedGrid 43 45) base43_45 &&
      basicTree 43 45 base43_45) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_45 : Prepared 43 45 := Or.inr ⟨base43_45,init43_45⟩
def base43_46 : Nat := baseWord 43 46
theorem init43_46 : initialOK (boxAt 43 46) (cachedGrid 43 46) base43_46 = true ∧
    basicTree 43 46 base43_46 = true := by
  have h : (initialOK (boxAt 43 46) (cachedGrid 43 46) base43_46 &&
      basicTree 43 46 base43_46) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_46 : Prepared 43 46 := Or.inr ⟨base43_46,init43_46⟩
def base43_47 : Nat := baseWord 43 47
theorem init43_47 : initialOK (boxAt 43 47) (cachedGrid 43 47) base43_47 = true ∧
    basicTree 43 47 base43_47 = true := by
  have h : (initialOK (boxAt 43 47) (cachedGrid 43 47) base43_47 &&
      basicTree 43 47 base43_47) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_47 : Prepared 43 47 := Or.inr ⟨base43_47,init43_47⟩

end Stage8Universal.D512
